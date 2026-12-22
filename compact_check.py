"""Offline tests for the five-byte format. Use Python 3.11+ without -O."""
from fractions import Fraction as Q
from math import isqrt
from cache import D, encode, encode_exact_sums, encode_interval, exact_decode, restore


def pack(q):
    # Concatenate as text in most significant field first order.
    bits = ''.join(f'{v:010b}' for v in reversed(q))
    return bytes(int(bits[i:i+8], 2) for i in (32, 24, 16, 8, 0))


def main():
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    assert D == Q(5057, 5000)
    assert 10057**2 - 5057*20000 == 3249
    assert 5057**1023 >= 99981 * 5000**1023
    assert D**2031 <= 99981**2 < D**2033
    assert encode_interval(0, 0, True) == 0
    assert encode_interval(99980, 99980, True) == 1016
    # Enclose all reachable half steps on a rational grid. Verify
    # threshold membership without logs, starting with b^(2m-1).
    scale = 1 << 65
    odd = D
    for m in range(1, 1017):
        k = isqrt((odd.numerator * scale**2) // odd.denominator)
        lo, hi = Q(k, scale)-1, Q(k+1, scale)-1
        assert 0 < lo < hi < 99980
        assert (lo+1)**2 < odd < (hi+1)**2
        assert encode_interval(lo, lo, True) == m-1
        assert encode_interval(hi, hi, True) == m
        assert encode_interval(lo, hi, True) is None
        odd *= D**2
    print("1016 reachable thresholds bracketed and tested, endpoint codes 0 and 1016")
    for i in range(4):
        for code in range(1024):
            q = [0]*4
            q[i] = code
            payload = pack(q)
            assert len(payload) == 5
            assert restore(payload, True) == [D**j-1 for j in q]
    for q in ([1023]*4, [1, 255, 256, 1023], [1016, 601, 524, 3]):
        assert restore(pack(q), True) == [D**j-1 for j in q]
    print("4096 individual field tests and 3 mixed byte patterns passed")
    # A binary64 input just above the first threshold. The exact code
    # follows from its rational square. libm output can vary by platform.
    x = float.fromhex("0x1.747f20bb31f9bp-8")
    assert D < (Q(x)+1)**2 < D**3
    assert encode_interval(x, x, True) == 1
    assert encode_exact_sums([x]*4, True) == pack([1]*4)
    assert encode_exact_sums([Q(1, 160000)]*4) == bytes([1, 0]*4)
    for arr in ([0, 1, 3], [-1, 1, 3, 4], [10, 1, 3, 99981]):
        try:
            encode_exact_sums(arr, True)
        except ValueError:
            continue
        raise AssertionError("invalid input accepted")
    observed = int.from_bytes(encode([x]*4, True), "little") % 1024
    print("first boundary probe, exact code 1, floating code", observed)
    # A realizable row, without an exp or a sum in floating point.
    # Twenty zero head logits, all tail logits equal to 8 log(t).
    t = Q(4584488349663390213, 2**65)
    r = [99980*t**j for j in (4, 5, 7, 8)]
    assert 0 < t < 1 and float(r[-1]) == x
    row = encode_exact_sums(r, True)
    assert row == pack([283, 121, 4, 1])
    rounded = list(map(float, r))
    assert encode_exact_sums(rounded, True) == row
    floating = encode(rounded, True)
    truth = r[-1]/(20+r[-1])
    errors = [abs(exact_decode(20, data, 1)-truth) for data in (row, floating)]
    assert errors[0] <= Q(876, 100000)
    print("uniform tail at T=1, exact and floating input paths", row.hex(), floating.hex())
    print("absolute error in percentage points (exact decoding)",
          *(f"{float(100*e):.8f}" for e in errors))
    # Zero tail (a limiting case) and a row of 100000 tied logits.
    for r, code in [(0, 0), (99980, 1016)]:
        data = pack([code]*4)
        assert data == encode_exact_sums([r]*4, True)
        truth = Q(r, 20+r)
        for j in range(129):
            assert abs(exact_decode(20, data, Q(128+j, 256))-truth) <= Q(876, 100000)
    print("two endpoint sums at 129 inverse temperatures passed")


if __name__ == "__main__":
    main()
