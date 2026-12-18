"""Independent CPU check of the 16 x 129 GPT-2 error table, including both cubic rules."""
from math import exp, floor, fsum, log, sqrt
from pathlib import Path
from statistics import mean
import json
import struct
import sys

from assets import verify

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from cache import encode, restore, decode, NODES
from replay import cubic


def check(path):
    verify(path,"gpt2-16.bin")
    raw = path.read_bytes()
    assert struct.unpack_from("<4i",raw)==(20240327,2,4,64)
    expected = json.loads(Path(__file__).with_name("measurements.json").read_bytes())["gpt2"]["f64"]
    errors = {key:[] for key in expected}
    for i in range(16):
        z = sorted(struct.unpack_from("<50257f",raw,3072+4*50257*i),reverse=True)
        head = [x-z[19] for x in z[:20]]
        tail = [x-z[19] for x in z[20:]]
        fields = [fsum(exp(s*x) for x in tail) for s in NODES]
        data = {16:encode(fields),10:encode(fields,True)}
        for j in range(128,257):
            s = j/256
            # Reference uses the highest logit as origin and head complement.
            denom = fsum(exp((x-z[0])*s) for x in z)
            ref = 1-fsum(exp((x-z[0])*s) for x in z[:20])/denom
            h = fsum(exp(x*s) for x in head)
            direct = (denom*exp(head[0]*s)-h)
            def prob(r):
                return r/(r+h)
            results = {"fixed":prob(restore(data[16])[-1]),
                       "direct16":prob((floor(200*sqrt(direct)+0.5)/200)**2)}
            for bits, payload in data.items():
                results[f"four{bits}"] = decode(head,payload,s)
                v = restore(payload)
                results[f"cubic{bits}"] = prob(exp(cubic(s,list(map(log,v)))))
            for key,pred in results.items():
                errors[key].append((100*abs(pred-ref),i,s))
    for key,pairs in errors.items():
        target = expected[key]
        worst,i,s = max(pairs)
        avg = mean(v for v,_,_ in pairs)
        print(key,len(pairs),f"{worst:.8f}",f"{avg:.8f}",i,s)
        assert len(pairs)==2064 and (i,s)==(target["row"],target["s"])
        assert max(abs(worst-target["max_pp"]),abs(avg-target["mean_pp"]))<1e-9


if __name__=="__main__":
    if not __debug__ or len(sys.argv)!=2:
        raise SystemExit("Use python experiments/gpt2.py INPUT_DIRECTORY with assertions enabled")
    check(Path(sys.argv[1])/"gpt2-16.bin")
