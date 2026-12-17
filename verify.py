"""Integer certificates for all temperatures. No floating point, no solver."""
from math import comb
from pathlib import Path

U = 10**8
J = (64, 80, 112, 128)
TABLE = [tuple(map(int, row.split())) for row in
         Path(__file__).with_name('weights.txt').read_text().splitlines()]
BIN = [[comb(i, j) for j in range(i+1)] for i in range(129)]

def cover(p, a=0, d=1):
    # w=(a+t)/d. After multiplying by d^n, each prefix sum
    # of coefficients must be nonnegative. Otherwise bisect.
    n = max(p)
    terms = [0]*(n+1)
    for i, v in p.items():
        scale = v*d**(n-i)
        for j in range(i, -1, -1):
            terms[j] += BIN[i][j]*scale
            scale *= a
    accum = 0
    for c in terms:
        accum += c
        if accum < 0:
            if d >= (1<<22):
                raise ValueError((p, a, d))
            return cover(p,2*a,2*d)+cover(p,2*a+1,2*d)
    return 1

def grid(alpha, delta, e, L=1000000):
    # Parameters in millionths. Certify each sign of the residual
    # with D=3*(w^k + 1/20000), for N <= 100000 and H >= 20.
    assert len(TABLE)==65
    leaves=0
    for k, c in enumerate(TABLE,64):
        assert len(c)==4
        for sign in (-1,1):
            # Noise constant delta/N, here N=99980. Use the slightly
            # stronger denominator 99000, also valid for N>=99000.
            p={0: 3*e*U*99 - delta*sum(map(abs,c))*20,
               k: (3*e-sign*L)*U*1980000}
            for j,b in zip(J,c):
                p[j]=p.get(j,0)+(sign*b*L-alpha*abs(b))*1980000
            leaves+=cover(p)
    return leaves

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    assert 10114**1023 >= 99981*10000**1023
    assert 10057**2 >= 10114*10000
    print('grid leaves',grid(5700,5700,7000))
    # w^63(1-w)^2 <= .018 (w^65 + 1/20000).
    print('chord leaves',cover({0:18,65:(18-1000)*20000,
                                64:2000*20000,63:-1000*20000}))

