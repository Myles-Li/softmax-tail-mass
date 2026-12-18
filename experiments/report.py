"""Offline audit of the released tables. No model download or PyTorch required."""
import argparse
import json
import math
from pathlib import Path
from statistics import mean

SAVED = Path(__file__).with_name("measurements.json")
METHODS = ("exact", "four16", "four10", "cubic16", "cubic10", "fixed")
METRICS = ("full_1","agreement","coarse_query","coarse_1","full_query",
           "coarse_9","coarse_12","coarse_15","full_9","full_12","full_15")
QUERIES = [9/16,3/4,15/16]


def average(rows):
    return list(map(mean,zip(*rows,strict=True)))


def read(path):
    with path.open(encoding="utf-8") as f:
        return json.load(f)


def check_errors(v, first, end, allowed):
    assert first <= v["row"] < end and v["s"] in allowed
    assert 0 <= v["mean_pp"] <= v["max_pp"] <= 100
    assert 0 <= v["pred"] <= 1 and 0 <= v["truth"] <= 1
    assert abs(100*abs(v["pred"]-v["truth"])-v["max_pp"]) < 5e-6


def audit(d):
    assert d["metrics"] == list(METRICS) and d["inverse_temperatures"] == QUERIES
    assert d["trainable"] == 50257*64
    for mode in ("f64","f32"):
        results = d["gpt2"][mode]
        assert set(results)==set(METHODS[1:]) | {"direct16"}
        print("GPT-2", mode, "max pp, mean pp, row, s")
        for method, v in results.items():
            check_errors(v,0,16,[i/256 for i in range(128,257)])
            print(f'{method:9} {v["max_pp"]:.8f} {v["mean_pp"]:.8f} {v["row"]:2} {v["s"]:.8f}')
    for phase in ("pilot","holdout"):
        d0 = d[phase]
        held = phase=="holdout"
        seed0 = 511 if held else 211
        n,rep,steps,cut,test = (40,3,20,1440,1920) if held else (8,8,24,1152,1152)
        width = rep*steps
        total = n*width
        m = n-test//width
        assert (d0["prompt_count"], d0["repeats"],d0["steps"],d0["train_end"],d0["test_start"]) == (n,rep,steps,cut,test)
        assert d0["sampling_seed"]==(99128 if held else 7721)
        assert len(d0["unique_prefixes_by_prompt"])==n
        assert all(steps <= x <= width-rep+1 for x in d0["unique_prefixes_by_prompt"])
        assert 0<=d0["prefix_tv_max"]<1e-3 and len(d0["suffix_sha256"])==64
        assert len(d0["runs"])==3*(len(METHODS)+1)
        by_method = {"before":[d0["before"]]}
        for method in METHODS+("full",):
            rows = [r for r in d0["runs"] if r["method"]==method]
            assert [r["seed"] for r in rows]==list(range(seed0,seed0+3))
            for r in rows:
                assert len(r["changed_vs_exact"])==m
                assert all(0<=v<=width for v in r["changed_vs_exact"])
                assert 0<=r["changed_vs_base"]<=total-test
                if method=="exact":
                    assert sum(r["changed_vs_exact"])==0
                if held:
                    grid = [[lr,step] for lr in (1e-5,5e-5) for step in (20,50,100)]
                    assert [v[:2] for v in r["validation"]]==grid
                    candidates = [[0.,0,d0["validation_before"]]]+r["validation"]
                    assert all(math.isfinite(v[2]) and v[2]>=0 for v in candidates)
                    assert r["selected"]==min(candidates,key=lambda v:v[2])[:2]
                else:
                    assert r["selected"]==[.00035,160] and not r["validation"]
            by_method[method]=[r["test_by_prompt"] for r in rows]
            if method=="full":
                continue
            splits={"all":(0,total),"train":(0,cut),"test":(test,total)}
            if held:
                splits["validation"]=(cut,test)
            errors=d0["tail"][method]
            assert set(errors)==set(splits)
            for group,(start,stop) in splits.items():
                check_errors(errors[group],start,stop,QUERIES)
                assert errors[group]["prompt"]==errors[group]["row"]//width
            assert errors["all"]["max_pp"]==max(errors[g]["max_pp"] for g in splits if g!="all")
            if method in ("four16","four10"):
                assert errors["all"]["max_pp"]<=.876
        print(phase, "test rows",total-test,"distinct prefixes",sum(d0["unique_prefixes_by_prompt"][-m:]))
        print("method     full_1    agree%   coarse_query coarse_1  full_query    max pp (all, test)")
        for name,blocks in by_method.items():
            for block in blocks:
                assert len(block)==m
                for row in block:
                    assert len(row)==len(METRICS) and all(math.isfinite(x) and x>=0 for x in row)
                    assert row[1]<=1 and abs(row[1]*width-round(row[1]*width))<1e-6
                    assert row[0]+1e-5>=row[3] and row[4]+1e-5>=row[2]
                    assert abs(mean(row[5:8])-row[2])<1e-5
                    assert abs(mean(row[8:11])-row[4])<1e-5
            f,a,q,c,u,*parts=average([average(block) for block in blocks])
            values=[f,100*a,q,c,u]
            if name not in ("before","full"):
                values.extend(d0["tail"][name][key]["max_pp"] for key in ("all","test"))
            print(f'{name:9}'," ".join(f'{x:10.6f}' for x in values))
        print("Full KL at s = 9/16, 12/16, 15/16. Top-choice changes vs exact per seed")
        for name,blocks in by_method.items():
            scores=average([average(block) for block in blocks])
            counts=[sum(r["changed_vs_exact"]) for r in d0["runs"] if r["method"]==name]
            print(f'{name:9}'," ".join(f'{v:.6f}' for v in scores[8:11]),counts)
        # The sampling unit here is an opening. Average optimizer seeds first.
        for name in ("exact","four10","fixed","full"):
            per_prompt=[average(rows) for rows in zip(*by_method[name],strict=True)]
            for col in (0,4):
                diff=[x[col]-b[col] for x,b in zip(per_prompt,d0["before"],strict=True)]
                loo=[mean(diff[:i]+diff[i+1:]) for i in range(m)]
                print(f'{name:9} {METRICS[col]}, lower on {sum(x<0 for x in diff)}/{m} prompts, '
                      f'leave-one-out mean change [{min(loo):+.6f}, {max(loo):+.6f}]')
    print("Offline consistency checks passed")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("file",nargs="?",type=Path,default=SAVED)
    audit(read(p.parse_args().file))
