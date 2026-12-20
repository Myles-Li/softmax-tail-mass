"""Match the embedded Lean coefficients and replay both prefix certificates.

Use --json to print all cells. A pair [a, d] denotes the closed interval
[a / 2**d, (a+1) / 2**d]. Nothing printed here is an input to Lean.
"""
import argparse
import ast
from collections import Counter
import json
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXPONENTS = (64, 80, 112, 128)
MAX_DEPTH = 9


def read_table():
    rows = [tuple(map(int, r.split())) for r in
            (HERE / "weights.txt").read_text(encoding="utf8").splitlines()]
    source = (HERE / "Bounds.lean").read_text(encoding="utf8")
    _, block = source.split("def table : Array Row := #[")
    block, _ = block.split("]\ndef atRow", 1)
    embedded = ast.literal_eval("[" + block + "]")
    if len(rows) != 65 or any(len(r) != 4 for r in rows) or rows != embedded:
        raise ValueError("Expected the same 65 four-tuples in weights.txt and Bounds.lean")
    return rows


def polynomial(c, k, sign, exact):
    # sign is -sigma in Section 5. Multiply by 10000 * 10**8 * A.
    # exact uses 5/99980 and 1/99980 as in Lean. The other check
    # tightens the allowance to 1/20000 and inflates noise to 1/99000.
    A = 99980 if exact else 99000
    scale = 10**8
    p = Counter()
    p[k] = (210 - sign*10000)*scale*A
    p[0] = (210*scale*5 if exact else 210*scale*A//20000) - 57*sum(map(abs, c))
    for i, u in zip(EXPONENTS, c, strict=True):
        p[i] += A*(sign*10000*u - 57*abs(u))
    return p


def partition(p, a=0, depth=0):
    # Expand 2^(128*depth) p((a+x)/2^depth) by the binomial theorem.
    coeff = [0]*129
    for i, u in p.items():
        for j in range(i+1):
            coeff[j] += (u * comb(i, j) * a**(i-j)) << (depth*(128-i))
    carry = 0
    for x in coeff:
        carry += x
        if carry < 0:
            if depth == MAX_DEPTH:
                raise ValueError(f"Uncertified cell {(a, depth)} for {dict(p)}")
            return partition(p, 2*a, depth+1) + partition(p, 2*a+1, depth+1)
    return [[a, depth]]


def certificate(table, exact):
    parts = {str((k, s)): partition(polynomial(c, k, s, exact))
             for k, c in enumerate(table, 64) for s in [-1, 1]}
    hist = Counter(depth for cells in parts.values() for _, depth in cells)
    for cells in parts.values():
        end = 0
        for a, d in cells:
            if end != a << (MAX_DEPTH-d):
                raise ValueError("Gap or overlap in dyadic partition")
            end += 1 << (MAX_DEPTH-d)
        if end != 1 << MAX_DEPTH:
            raise ValueError("Incomplete partition")
    return dict(polynomials=len(parts), leaves=sum(hist.values()), depth=max(hist),
                hist=dict(sorted(hist.items())), cells=parts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="print the full partitions")
    args = parser.parse_args()
    table = read_table()
    cases = {"verify": certificate(table, False), "tableOK": certificate(table, True)}
    if args.json:
        print(json.dumps(cases, indent=1))
    else:
        print("Matched 65 rows (260 integers) in Bounds.lean and weights.txt")
        for name, case in cases.items():
            print(name, "{polynomials} polynomials, {leaves} leaves, depth {depth}".format(**case))
        print("Identical partitions:", cases["verify"]["cells"] == cases["tableOK"]["cells"])


if __name__ == "__main__":
    main()
