"""Independent proof replay by Bernstein subdivision and rational arithmetic."""
from fractions import Fraction as Q
from pathlib import Path
from math import comb, lcm

def bernstein(poly):
    n = max(poly)
    # w^i = sum_{r>=i} binom(r,i)/binom(n,i) B_{r,n}(w)
    scaled = {i:a/comb(n,i) for i,a in poly.items()}
    den=lcm(*(a.denominator for a in scaled.values()))
    b=[sum(int(v*den)*comb(r,i) for i,v in scaled.items() if i<=r) for r in range(n+1)]
    def part(vec,k):
        if min(vec)>=0:
            return 1
        assert k>0
        left,right=[],[]
        for i in range(n+1):
            left.append(vec[0]<<(n-i))
            right.append(vec[-1]<<(n-i))
            vec=[x+y for x,y in zip(vec,vec[1:])]
        return part(left,k-1)+part(right[::-1],k-1)
    return part(b,15)

def main():
    table=Path(__file__).with_name('weights.txt').read_text().splitlines()
    assert len(table)==65
    leaves=0
    for k,row in enumerate(table,64):
        c=[Q(int(x),10**8) for x in row.split()]
        assert len(c)==4
        for sign in [1,-1]:
            f={0:Q(21,1000)*Q(5,99980),k:Q(21,1000)+sign}
            for j,b in zip([64,80,112,128],c):
                f[0]-=abs(b)*Q(57,10000)/99980
                f[j]=f.get(j,0)-sign*b-abs(b)*Q(57,10000)
            leaves+=bernstein(f)
    print("Bernstein leaves",leaves,bernstein({0:Q(18,20000000),
        63:Q(-1),64:Q(2),65:Q(-982,1000)}))
    # Rational counterexample to cubic interpolation of log R at the same nodes.
    r=[4+99976*Q(7,40)**i for i in [4,5,7,8]]
    codes=[1978,904,424,404]
    for a,b in zip(codes,r):
        assert (2*a-1)**2<=160000*b<(2*a+1)**2
    y=4+99976*Q(7,40)**6
    assert y/(20+y)<Q(256,1000)
    for a,b,c,d in [r,[Q(q**2,40000) for q in codes]]:
        assert b**4*c**4/(a*d)>Q(15,2)**6
    assert Q(15,55)-Q(256,1000)>Q(16,1000)
    print("log cubic gap > 1.6 pp")
    # Hand checks of both branches by the concave lower bound on the margin.
    assert Q('1.72')**7<=45 and 45**2<5**5
    assert Q('5.27')**5<=64**2<=Q('5.28')**5
    assert Q('.43')**4*32>=1 and Q('1.54')**8<=32<=Q('1.55')**8
    for m,a,b,c,p,x,zmin,zmax,Y in [
        (1,32,45,64,1310,Q(1,2),Q('5.27'),Q('5.28'),[Q('1.72'),Q(5)]),
        (5,16,32,32,7415,Q(1,8),Q('1.54'),Q('1.55'),[Q(0),Q('.43')])]:
        assert m*(1+a)*(1+b)*(1+c)+p==99980
        for y in Y:
            d=Q(1,10**9)
            L=20+p*d+m*(1+d)*(1+x)*(1+y)*(1+zmax)/2
            assert 20*m*(1-d)*(1-x)*abs(1-y)*(zmin-1)>Q('.028')*L**2
    print("two continuous families pass")
if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    main()
