"""Fallback for rational relative logits and rational queries.
No dependencies. Slow reference, no hardware rounding assumptions.
"""
from fractions import Fraction as Q
from struct import pack
from cache import encode_interval, restore, estimate

def down(x,d):
    return x//d

def up(x,d):
    return -((-x)//d)

def expneg(x,bits=112,layers=56):
    """Integers enclosing exp(-x), scaled by 2^bits."""
    x=Q(x)
    if x<0:
        raise ValueError("nonnegative argument required")
    D=1<<bits
    p=x.numerator
    q=x.denominator<<layers
    a=down(max(0,q-p)*D,q)
    b=up(q*D,q+p)
    for _ in range(layers):
        a,b=down(a*a,D),up(b*b,D)
    return a,b

def bounds(groups,bits,layers):
    """Groups are pairs of multiplicity and nonnegative gap below rank 20."""
    D=1<<bits
    lo=[0]*4
    hi=[0]*4
    count=0
    for m,gap in groups:
        if not isinstance(m,int) or m<0:
            raise ValueError("invalid count")
        count+=m
        a,b=expneg(Q(gap)/8,bits,layers)
        for i,j in enumerate((4,5,7,8)):
            lo[i]+=m*down(a**j,D**(j-1))
            hi[i]+=m*up(b**j,D**(j-1))
    if not 0<count<=99980:
        raise ValueError("invalid row")
    return [(Q(a,D),Q(b,D)) for a,b in zip(lo,hi)]

def certified_cache(groups,compact=False):
    groups=tuple(groups)
    for m in [56,112,224]:
        codes=[encode_interval(a,b,compact) for a,b in bounds(groups,2*m,m)]
        if None not in codes:
            if compact:
                return sum(c<<(10*j) for j,c in enumerate(codes)).to_bytes(5,'little')
            return pack('<4H',*codes)
    raise ArithmeticError("unresolved cell boundary")

def certified_read(head,data,s):
    head=list(map(Q,head))
    s=Q(s)
    if len(head)!=20 or min(head)!=0 or head[-1]!=0:
        raise ValueError("bad relative head")
    r=estimate(restore(data,True),s)
    z=max(head)
    a,b=expneg(s*z)
    lo,hi=zip(*(expneg(s*(z-x)) for x in head))
    L=r*a/(r*a+sum(hi))
    U=r*b/(r*b+sum(lo))
    if U-L>Q(1,1000000):
        raise ArithmeticError("excessive enclosure width")
    return (L+U)/2

if __name__=='__main__':
    from cache import encode,decode
    from math import exp
    head=[Q(12,5)]*3+[Q(0)]*17
    for compact in (False,True):
        for groups in [[(99980,0)],[(4,0),(99976,14)],[(99980,10**10)],[(8,1),(99972,40)]]:
            b=certified_cache(groups,compact)
            assert b==encode([sum(m*exp(-s*x) for m,x in groups)
                              for s in [.5,.625,.875,1]],compact)
            for s in [Q(1,2),Q(137,256),Q(5,7),Q(1)]:
                p=certified_read(head,b,s)
                assert abs(p-decode(list(map(float,head)),b,float(s)))<1e-10
    print("integer fallback checks passed")

