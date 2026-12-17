"""Reconstruct three preliminary exact collisions directly from their roots."""
from fractions import Fraction as F
from math import isqrt

def test(base, scale, order, powers, query, copies, minimum):
    # Expand prod(X - r), coefficients in descending order.
    poly=[1]
    for p in [0]+powers:
        factor=base**p
        poly=[a-factor*b for a,b in zip(poly+[0],[0]+poly)]
    count=[abs(a)*copies for a in poly]
    rem=99980-sum(count[::2])
    assert rem==99980-sum(count[1::2])>=0
    def sums(s):
        sides=[]
        for side in (0,1):
            a=b=F(rem,2**int(64*s))
            assert (64*s).denominator==1
            for i in range(side,len(poly),2):
                # Every query has integral 2*order*s.
                k=2*order*s
                assert k.denominator==1
                square=(scale/base**i)**int(k)
                n=isqrt(square.numerator*10**48//square.denominator)
                a+=F(count[i]*n,10**24)
                b+=F(count[i]*(n+1),10**24)
            sides.append((a/(20+a),b/(20+b)))
        return sides
    for p in powers:
        assert sum(c*(scale/base**i)**p for i,c in enumerate(poly))==0
    (a,_a),(b,_b)=sums(query)
    assert b-_a>minimum
    print("powers",powers,"over",order,"counts",count,"pad",rem,"query",query,
          "half gap (pp)",round(float((b-_a)*50),8))

if __name__=='__main__':
    test(16,F(1,4),2,[1,2],F(3,4),22,F(149,1000))
    test(3,F(9801,10000),4,[2,3,4],F(7,8),4,F(205,10000))
    test(4,F(255,256),4,[1,2,4],F(3,4),4,F(15,100))
