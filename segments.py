"""Regenerate the tangent certificates in Bounds.lean, without a solver."""
from pathlib import Path
import sys
from softcheck import read_table, polynomial

D = 65536


def cells(p):
    def passes(a, b):
        m = (a+b)//2
        for t in (a, b):
            total = 0
            for n, v in p:
                term = t**n
                if v > 0 and n > 0:
                    term = m**n + n*(t-m)*m**(n-1)
                total += v * term * D**(128-n)
            if total < 0:
                return False
        return True

    ends = []
    a = 0
    while a < D:
        # A convenient search heuristic. Neither monotonicity nor
        # minimality is assumed. Check the chosen segment explicitly.
        lo, hi = a, D+1
        while hi-lo > 1:
            b = (hi+lo)//2
            if passes(a, b):
                lo = b
            else:
                hi = b
        if lo == a or not passes(a, lo):
            raise ValueError(f"no valid step from {a}")
        ends.append(lo)
        a = lo
    return ends


def terms(c, k, sign):
    # Keep the query term separate even at a measurement knot.
    # Combining equal exponents before splitting by sign changes
    # the tangent test, although it leaves the polynomial unchanged.
    scale = 10**8
    terms = [(0, 210*scale*5 - 57*sum(map(abs, c))),
             (k, (210-sign*10000)*scale*99980)]
    terms += [(j, (sign*10000*u - 57*abs(u))*99980)
              for j, u in zip((64, 80, 112, 128), c, strict=True)]
    merged = {}
    for i, v in terms:
        merged[i] = merged.get(i, 0) + v
    if merged != dict(polynomial(c, k, sign, True)):
        raise ValueError("coefficient mismatch")
    return terms


def render():
    lines, counts = [], []
    for k, c in enumerate(read_table(), 64):
        pos, neg = (cells(terms(c, k, sign)) for sign in (1, -1))
        counts.append((len(pos) + len(neg), k))
        lines.append(f"  ({pos},\n   {neg})")
    return ",\n".join(lines), counts


if __name__ == "__main__":
    data, counts = render()
    if sys.argv[1:] == ["--print"]:
        print(data)
    elif len(sys.argv) == 1:
        lean = Path(__file__).with_name("Bounds.lean").read_text(encoding="utf8")
        _, chunk = lean.split("def parts : Array (Ends × Ends) := #[\n")
        if data != chunk.split("\n]\n", 1)[0]:
            raise ValueError("the regenerated endpoints differ from Bounds.lean")
        print("130 signed polynomials,", sum(n for n, _ in counts), "segments")
        print("largest row (count, exponent)", max(counts))
    else:
        raise SystemExit("usage: python -B segments.py [--print]")
