"""Optional single-GPU experiment. Specify separate input and output paths."""
import argparse
import json
import os
from pathlib import Path
import platform
import subprocess
import time

import torch
import torch.nn.functional as F

from assets import FILES, verify
from models import Neo, digest, generate
from targets import KINDS, QUERY, gpt2, targets


def check(initial=False):
    def smi(query):
        return subprocess.check_output(["nvidia-smi",query,"--format=csv,noheader,nounits"],
                                       text=True).strip().splitlines()
    seen = smi("--query-compute-apps=pid,process_name")
    for line in seen:
        pid, _, proc = line.partition(",")
        if pid.strip()!=str(os.getpid()) and not proc.lower().endswith(("chatgpt.exe","dwm.exe","explorer.exe")):
            raise RuntimeError("Other compute activity detected")
    free, temp, usage = map(int,smi("--query-gpu=memory.free,temperature.gpu,utilization.gpu")[0].split(","))
    if free < 3000 or temp >= 82 or (initial and usage > 25):
        raise RuntimeError(f"Insufficient headroom: {free} MiB, {temp} degrees, {usage}%")
    return [free,temp,usage]


def bucket(student, ids):
    head = student.gather(1,ids)
    other = student.scatter(1,ids,-torch.inf).logsumexp(1,keepdim=True)
    return torch.cat([head,other],1).log_softmax(1)


def kl(teacher_log, student_log):
    return (teacher_log.exp()*(teacher_log-student_log)).sum(1)


@torch.no_grad()
def evaluate(w, data, start, stop, width, validation=False):
    logits, hidden, ids, exact, scales = data
    rows, preds = [], []
    for p in range(start,stop,64):
        ix = slice(p,min(stop,p+64))
        a = F.linear(hidden[ix],w)
        pick = ids[ix]
        coarse = []
        for j,s in enumerate(scales):
            y = exact[j,ix]
            coarse.append((y*(y.clamp_min(1e-30).log()-bucket(a*s,pick))).sum(1))
        if validation:
            rows.append(torch.cat(coarse))
            continue
        full = logits[ix].log_softmax(1)
        match = (a.argmax(1)==full.argmax(1)).float()
        # Cross the two temperatures/aggregation choices to remove the confound.
        c1 = kl(bucket(logits[ix],pick),bucket(a,pick))
        fq = [kl((logits[ix]*s).log_softmax(1),(a*s).log_softmax(1)) for s in scales]
        preds.append(a.argmax(1))
        rows.append(torch.stack([kl(full,a.log_softmax(1)),match,torch.stack(coarse).mean(0),
                                 c1,torch.stack(fq).mean(0),*coarse,*fq],1))
    if validation:
        return float(torch.cat(rows).mean())
    matrix = torch.cat(rows)
    assert torch.isfinite(matrix).all()
    return matrix.double().view(-1,width,11).mean(1).tolist(), torch.cat(preds)


def adapt(base, data, schedules, labels, lr, second, cut, test, width):
    w = base.detach().clone().requires_grad_()
    opt = torch.optim.AdamW([w],lr=lr,weight_decay=0.,fused=True)
    for step,(batch,temp) in enumerate(zip(*schedules),1):
        pred = F.linear(data[1][batch],w)*data[4][temp,None]
        if labels is None:
            # Additional diagnostic. Requires complete teacher logits for the batch.
            target = (data[0][batch]*data[4][temp,None]).softmax(1)
            log_q = pred.log_softmax(1)
        else:
            target = labels[temp,batch]
            log_q = bucket(pred,data[2][batch])
        loss = -(target*log_q).sum(1).mean()
        opt.zero_grad(set_to_none=True)
        loss.backward()
        opt.step()
        if second and step in (20,50,100):
            score = evaluate(w.detach(),data,cut,test,width,validation=True)
            if not 0 <= score < float("inf"):
                raise ArithmeticError("Invalid validation score")
            yield score,step,w.detach()
    if not second:
        yield None,step,w.detach()


def seconds(origin):
    torch.cuda.synchronize()
    return round(time.perf_counter()-origin,3)


def round_run(inputs,teacher,student,second):
    torch.cuda.reset_peak_memory_stats()
    start = time.perf_counter()
    logits,hidden,info = generate(inputs,teacher,student,second,check)
    generation = seconds(start)
    width = info["repeats"]*info["steps"]
    cut,test = (24*width,32*width) if second else (6*width,6*width)
    start = time.perf_counter()
    ids,ys,scales,errors,ties = targets(logits,cut,test,width)
    data = logits,hidden,ids,ys["exact"],scales
    base = student.head.detach()
    initial_hash = digest(base)
    before, original_ids = evaluate(base,data,test,len(logits),width)
    val0 = evaluate(base,data,cut,test,width,True) if second else None
    setup = seconds(start)
    start = time.perf_counter()
    runs = []
    seeds = (511,512,513) if second else (211,212,213)
    steps = 100 if second else 160
    for seed in seeds:
        check()
        torch.manual_seed(seed)
        schedules = (torch.randint(cut,(steps,64),device="cuda"),
                     torch.randint(3,(steps,64),device="cuda"))
        reference_ids = None
        for kind in KINDS+("full",):
            chosen = base
            best = val0
            cfg = [0.,0]
            history = []
            for lr in ((1e-5,5e-5) if second else (0.00035,)):
                for score,it,weights in adapt(base,data,schedules,ys.get(kind),lr,second,cut,test,width):
                    if second:
                        history.append([lr,it,score])
                    if not second or score < best:
                        chosen,best,cfg = weights.clone(),score,[lr,it]
            metrics, pred_ids = evaluate(chosen,data,test,len(logits),width)
            if kind=="exact":
                reference_ids = pred_ids
            changed = (pred_ids!=reference_ids).view(-1,width).sum(1).tolist()
            runs.append(dict(seed=seed,method=kind,selected=cfg,validation=history,
                             changed_vs_exact=changed,changed_vs_base=int((pred_ids!=original_ids).sum()),
                             test_by_prompt=metrics))
        print("finished",seed,flush=True)
    assert digest(student.head)==initial_hash
    info.update(train_end=cut,test_start=test,before=before,validation_before=val0,
                runs=runs,tail=errors,rank_20_ties=ties,seconds_generation=generation,
                seconds_targets_and_base=setup,seconds_fit_and_evaluate=seconds(start),
                peak_allocated_mib=round(torch.cuda.max_memory_allocated()/2**20,2))
    return info


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs",type=Path)
    parser.add_argument("output",type=Path)
    args = parser.parse_args()
    if not __debug__ or args.output.exists():
        parser.error("Use assertions and a fresh output file")
    for name in FILES:
        verify(args.inputs/name,name)
    print("free MiB, degrees C, utilization %",check(True),flush=True)
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    torch.set_float32_matmul_precision("highest")
    torch.cuda.set_per_process_memory_fraction(0.31)
    result = dict(python=platform.python_version(),torch=str(torch.__version__),
                  cuda=torch.version.cuda,device=torch.cuda.get_device_name(),
                  metrics=["full_1","agreement","coarse_query","coarse_1","full_query",
                           "coarse_9","coarse_12","coarse_15","full_9","full_12","full_15"],
                  inverse_temperatures=QUERY)
    with torch.no_grad():
        result["gpt2"] = gpt2(args.inputs/"gpt2-16.bin","cuda")
        teacher = Neo(args.inputs,28,"cuda")
        student = Neo(args.inputs,1,"cuda")
    result["trainable"] = student.head.numel()
    for key in ("pilot","holdout"):
        print(key,flush=True)
        result[key] = round_run(args.inputs,teacher,student,key=="holdout")
        print("check",check(),flush=True)
    with args.output.open("x",encoding="utf-8",newline="\n") as f:
        json.dump(result,f,indent=2,allow_nan=False)
        f.write("\n")


if __name__=="__main__":
    main()
