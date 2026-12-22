"""Reference implementation. The default path uses binary64.
The exact functions operate on rational sums (or rational enclosures).
"""
from fractions import Fraction as Q
from math import exp, floor, fsum, isqrt, log, log1p, isfinite
from struct import pack, unpack
from verify import TABLE, U, J

NODES = tuple(i/128 for i in J)
BASE = 1.0114
D = Q(5057,5000)
assert 1+D > 2 and len(TABLE)==65

def encode(r, compact=False):
    """Supply four unrounded tail sums. Returns little-endian bytes."""
    if len(r)!=4 or not all(0<=v<=99980 for v in r):
        raise ValueError("need four finite sums in [0,99980]")
    if compact:
        return sum(floor(log1p(v)/log(BASE)+.5) << (10*j)
                   for j,v in enumerate(r)).to_bytes(5,'little')
    return pack('<4H', *(floor(200*v**.5+.5) for v in r))

def encode_interval(lo,hi,compact=False):
    """One node. Return exact code, or None for an ambiguous enclosure."""
    if not 0<=lo<=hi<=99980:
        raise ValueError("bad enclosure")
    def code(v):
        v=Q(v)
        if compact:
            a,b=0,1024
            while b-a>1:
                m=(a+b)//2
                if (1+v)**2>=D**(2*m-1):
                    a=m
                else:
                    b=m
            return a
        v*=160000
        return (isqrt(v.numerator//v.denominator)+1)//2
    a=code(lo)
    return a if lo==hi or a==code(hi) else None

def encode_exact_sums(r, compact=False):
    """Encode four supplied rational sums exactly, including half steps.

    A float input denotes its exact binary rational value. This cannot
    undo errors accumulated while computing a sum from model logits.
    """
    if len(r) != 4:
        raise ValueError("expected four sums")
    q = [encode_interval(x, x, compact) for x in r]
    if compact:
        return sum(x << (10*j) for j, x in enumerate(q)).to_bytes(5, "little")
    return pack("<4H", *q)


def restore(data,exact=False):
    if len(data)==5:
        n=int.from_bytes(data,'little')
        return [(D if exact else BASE)**((n>>(10*i))&1023)-1 for i in range(4)]
    if len(data)==8:
        return [Q(v*v,40000) if exact else v*v/40000 for v in unpack('<4H',data)]
    raise ValueError("expected 5 or 8 bytes")

def estimate(r,s):
    if not .5<=s<=1:
        raise ValueError("inverse temperature outside range")
    j=min(63,floor(128*s)-64)
    t=128*s-(64+j)
    return max(0,sum(((1-t)*a+t*b)*v for a,b,v in zip(TABLE[j],TABLE[j+1],r))/U)

def decode(head,data,s):
    """head contains 20 descending logits relative to the twentieth."""
    if len(head)!=20 or head[-1]!=0 or not all(isfinite(v) and v>=0 for v in head):
        raise ValueError("expected normalized head")
    r=estimate(restore(data),s)
    a=max(head)
    v=r*exp(-s*a)
    return v/(v+fsum(exp(s*(x-a)) for x in head))

def guarded(head,data,s,candidate):
    """Project a preferred probability onto a certified interval (float path)."""
    r=estimate(restore(data),s)
    e=.0255945
    a=max(head)
    f=exp(-s*a)
    h=fsum(exp(s*(x-a)) for x in head)
    u=max(0.,(r-5*e)/(1+e))*f
    v=(r+5*e)/(1-e)*f
    return max(0.,v/(h+v)-.00876,min(1.,u/(h+u)+.00876,candidate))

def exact_decode(H,data,s):
    """Exact on rational H and s. Enclose H by evaluating both endpoints."""
    if H<20:
        raise ValueError("head mass too small")
    r=estimate(restore(data,True),Q(s))
    return r/(r+Q(H))

if __name__=='__main__':
    for compact in [False,True]:
        row=[99980]*4
        data=encode(row,compact)
        assert len(data)==(5 if compact else 8)
        for v in [Q(0), Q(1,160000), Q(5), Q(99980)]:
            code=encode_interval(v,v,compact)
            assert code is not None
            payload=encode([float(v)]*4,compact)
            assert (int.from_bytes(payload,'little') & (1023 if compact else 65535))==code
        for s in [Q(1,2),Q(5,7),Q(1)]:
            p=exact_decode(20,data,s)
            assert abs(p-Q(99980,100000))<Q(1,100)
            assert abs(decode([0]*20,data,float(s))-p)<1e-12
        print(len(data),'bytes',data.hex(),decode([0]*20,data,.7))
    assert encode_interval(0,Q(1,160000)) is None
    assert encode_interval(Q(1,160000),Q(1,160000))==1
