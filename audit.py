"""Integer enclosures for two real rows, plus exact quantizer boundary tests."""
from fractions import Fraction as Q
from cache import encode_interval, encode, D
from intervals import bounds, expneg, certified_read
from replay import real
from math import exp, fsum
from struct import unpack

def boundary():
    for q in [0,1,9,999,32767,63238]:
        u=Q((2*q+1)**2,160000)
        assert encode_interval(u,u)==q+1
        assert encode_interval(u-Q(1,10**30),u) is None
        assert encode_interval(u+Q(1,10**30),u+Q(1,10**30))==q+1
    for q in [0,1,5,700,1014]:
        assert encode_interval(D**q-1,D**q-1,True)==q
        assert encode_interval(D**q-1,D**(q+1)-1,True) is None
    assert D**1016-1>99980
    assert encode_interval(99980,99980,True)==1016
    print("rounding boundaries passed")

def audit():
    # Reproduce two maxima with inputs represented exactly as dyadic rationals.
    for i,(head,tail) in enumerate(real()):
        if i not in [4,6]:
            continue
        s=Q(139,256) if i==4 else Q(180,256)
        intervals=bounds([(n,-Q(x)) for n,x in tail],112,56)
        a,b=zip(*(expneg(-s*Q(x)) for _,x in tail))
        l,h=sum(a),sum(b)
        # Each reciprocal encloses one positive head weight.
        A,B=zip(*(expneg(s*Q(x)) for x in head))
        scale=1<<112
        L=l/(l+sum(Q(scale**2,k) for k in A))
        H=h/(h+sum(Q(scale**2,k) for k in B))
        assert 0<=H-L<Q(1,10**12)
        for small in [False,True]:
            codes=[encode_interval(x,y,small) for x,y in intervals]
            assert None not in codes
            raw=[fsum(n*exp(x*j/8) for n,x in tail) for j in [4,5,7,8]]
            data=encode(raw,small)
            ints=[(int.from_bytes(data,'little')>>(10*j)) & 1023 for j in range(4)] if small else list(unpack('<4H',data))
            assert ints==codes
            y=certified_read(head,data,s)
            assert max(abs(L-y),abs(H-y))<=Q(1,100)
            print('row',i,'s',s,'bytes',len(data),'codes',codes,
                  'truth',round(float(L),10),'estimate',round(float(y),10))
if __name__=='__main__':
    import sys
    boundary()
    if '--real' in sys.argv:
        audit()

