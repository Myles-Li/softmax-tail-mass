"""Materialize both cache formats and compare with direct softmax."""
import math
import struct
import sys
from pathlib import Path

import torch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import cache

QUERY = (9/16, 3/4, 15/16)
KINDS = ("exact", "four16", "four10", "cubic16", "cubic10", "fixed")


def coeffs(query):
    table = query.new_tensor(cache.TABLE) / cache.U
    x = query * 128 - 64
    i = x.long().clamp(max=63)
    interp = torch.lerp(table[i], table[i+1], (x-i)[:,None])
    cubic = torch.stack([math.prod((query-b)/(a-b) for b in cache.NODES if a != b)
                         for a in cache.NODES], 1)
    return interp, cubic


def packed(r):
    """Use the published byte encoder and decoder even in the training replay."""
    ans = []
    rows = r.T.tolist()
    for small in (False,True):
        data = [cache.encode(row,small) for row in rows]
        assert all(len(b)==(5 if small else 8) for b in data)
        values = r.new_tensor([cache.restore(b) for b in data]).T
        # Check whether the preliminary nearest-even code path changes these inputs.
        old = (torch.expm1((r.log1p()/math.log(cache.BASE)).round()*math.log(cache.BASE))
               if small else (torch.round(200*r.sqrt())/200)**2)
        torch.testing.assert_close(values,old,rtol=1e-11,atol=1e-12)
        ans.append(values)
    return ans


def gpt2(path, device):
    buf = bytearray(path.read_bytes())
    assert struct.unpack_from("<4i",buf)==(20240327,2,4,64) and sys.byteorder=="little"
    x = torch.frombuffer(buf,dtype=torch.float32,offset=3072).view(16,50257).to(device)
    x = x.double().sort(1,descending=True).values
    x = x - x[:,19:20]
    s = torch.arange(128,257,dtype=torch.float64,device=device)/256
    head = (s[:,None,None]*x[None,:,:20]).exp().sum(2)
    full = torch.stack([(x[:,20:]*t).exp().sum(1) for t in s])
    truth = full/(head+full)
    nodes = full[[0,32,96,128]]
    v16,v10 = packed(nodes)
    table, cubic = coeffs(s)
    out = {}
    for name,dtype in [("f64",torch.float64),("f32",torch.float32)]:
        out[name] = {}
        for kind in KINDS[1:]+("direct16",):
            sums = v10 if kind.endswith("10") else v16
            if kind == "direct16":
                pred = (torch.floor(200*full.sqrt()+0.5)/200)**2
            elif kind == "fixed":
                pred = v16[-1:].expand_as(full)
            elif kind.startswith("four"):
                pred = (table.to(dtype) @ sums.to(dtype)).clamp_min(0.)
            else:
                pred = (cubic.to(dtype) @ sums.log().to(dtype)).exp()
            prob = pred.to(dtype)/(pred.to(dtype)+head.to(dtype))
            err = 100*(prob.double()-truth).abs()
            q,row = divmod(int(err.argmax()),16)
            out[name][kind] = dict(max_pp=float(err.max()),mean_pp=float(err.mean()),
                                   row=row,s=float(s[q]),truth=float(truth[q,row]),pred=float(prob[q,row]))
    return out


def targets(logits, cut, test, per_prompt):
    s = logits.new_tensor(QUERY,dtype=torch.float64)
    table,cubic = coeffs(s)
    pieces = {k:[] for k in KINDS}
    ids = []
    tie_rows = 0
    for part in logits.split(64):
        part = part.double()
        # Input order is vocabulary ID order. Preserve it across ties.
        high,ix = part.sort(dim=1,descending=True,stable=True)
        tie_rows += int((high[:,19]==high[:,20]).sum())
        ix = ix[:,:20].contiguous()
        ids.append(ix)
        x = part - high[:,19:20]
        low = x.scatter(1, ix, -torch.inf)
        h = x.gather(1,ix)
        head = (s[:,None,None]*h[None]).exp()
        def sums(nodes):
            return torch.stack([(low*z).exp().sum(1) for z in nodes])
        exact = sums(QUERY)
        v16,v10 = packed(sums(cache.NODES))
        predictions = {"exact":exact, "fixed":v16[-1:].expand_as(exact)}
        for bits, v in (("10",v10),("16",v16)):
            predictions["four"+bits] = (table @ v).clamp_min(0.)
            predictions["cubic"+bits] = (cubic @ v.clamp_min(1e-14).log()).exp()
        for name,r in predictions.items():
            y = torch.cat([head,r.unsqueeze(-1)],2)
            y = y/y.sum(-1,keepdim=True)
            if name=="exact":
                for j,t in enumerate(QUERY):
                    p = (t*part).softmax(1)
                    torch.testing.assert_close(y[j,:,:20],p.gather(1,ix),rtol=1e-11,atol=1e-12)
                    torch.testing.assert_close(y[j,:,20],p.scatter(1,ix,0.).sum(1),rtol=1e-11,atol=1e-12)
            pieces[name].append(y.float())
    ys = {k:torch.cat(v,dim=1) for k,v in pieces.items()}
    report = {}
    for k,y in ys.items():
        err = 100*(y[:,:,20]-ys["exact"][:,:,20]).abs()
        assert torch.isfinite(err).all()
        report[k] = {}
        for name,start,stop in [("all",0,len(logits)),("train",0,cut),("validation",cut,test),("test",test,len(logits))]:
            if start == stop:
                continue
            e = err[:,start:stop]
            j,row = divmod(int(e.argmax()),stop-start)
            i = start+row
            report[k][name] = dict(max_pp=float(e.max()),mean_pp=float(e.mean()),row=i,
                prompt=i//per_prompt,s=QUERY[j],truth=float(ys["exact"][j,i,20]),pred=float(y[j,i,20]))
    return torch.cat(ids),ys,s.float(),report,tie_rows
