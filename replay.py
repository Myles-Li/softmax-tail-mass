"""Frozen scalar comparisons. Python standard library. Use --real for range download."""
from cache import *
from itertools import product
from random import Random
from math import prod, sqrt
import sys

def witnesses(t):
    m,a,b,c,p=(1,32,45,64,1310) if t>=.7 else (5,16,32,32,7415)
    assert m*(1+a)*(1+b)*(1+c)+p==99980
    for side in [0,1]:
        r=[(p,-20*log(10))]
        for i,j,k in product((0,1),repeat=3):
            l=(side+i+j+k)%2
            r.append((m*a**i*b**j*c**k,-2*i*log(a)-j*log(b)/t-k*log(c)-20*l*log(10)))
        yield [0.]*20,r

def stress():
    for t in (.500001,.625,.699999,.7,.75,.875,.999999):
        yield from witnesses(t)
    for n in [1,20,99980]:
        for x in [0,-8,-12,-16,-23,-40,-90,-10000]:
            yield [0.]*20,[(n,x),(99980-n,-10000)]
    yield [1000.]*19+[0.],[(99980,0.)]
    for b,z,d,m,c in [(16,.25,2,22,[1,273,4368,4096]),
                       (3,.9801,4,4,[1,118,3276,22842,19683]),
                       (4,255/256,4,4,[1,277,5460,21568,16384])]:
        for i in (0,1):
            r=[(m*c[j],d*(log(z)-j*log(b))) for j in range(i,len(c),2)]
            yield [0.]*20,r+[(99980-sum(n for n,_ in r),-64*log(2))]

    yield [0.]*20,[(4,0.),(99976,8*log(7/40))]

def synthetic():
    rng=Random(896351)
    for _ in range(128):
        h=rng.uniform(0,6)
        head=sorted([rng.uniform(0,h) for _ in range(19)],reverse=True)+[0.]
        cuts=[0]+sorted(rng.sample(range(1,99980),6))+[99980]
        yield head,[(b-a,-rng.uniform(0,36)) for a,b in zip(cuts,cuts[1:])]

def real():
    import hashlib,struct,urllib.request
    version='3f334304c1d7897581792d5e982ed7f86b69f468'
    url='https://huggingface.co/datasets/karpathy/llmc-starter-pack/resolve/'+version+'/gpt2_124M_debug_state.bin'
    V=50257
    end=3072+4*V*16
    req=urllib.request.Request(url,headers={'Range':'bytes=0-'+str(end-1)})
    with urllib.request.urlopen(req,timeout=20) as f:
        if f.status!=206 or not f.headers.get('Content-Range','').startswith('bytes 0-'+str(end-1)+'/'):
            raise ValueError("range unavailable, refusing full download")
        b=f.read(end)
    assert len(b)==end and struct.unpack_from('<4i',b)==(20240327,2,4,64)
    assert hashlib.sha256(b).hexdigest()=='bcd9ee9de9278d204e68219a65613f9d3cd61c4ab9cf208d055714fbb47c97de'
    print('range SHA256',hashlib.sha256(b).hexdigest())
    for i in range(16):
        row=sorted(struct.unpack_from('<50257f',b,3072+4*V*i),reverse=True)
        assert all(map(isfinite,row))
        yield [v-row[19] for v in row[:20]],[(1,v-row[19]) for v in row[20:]]

def lerp(s,r,nodes=NODES):
    j=next(i for i in range(1,4) if nodes[i]>=s)
    return r[j-1]+(r[j]-r[j-1])*(s-nodes[j-1])/(nodes[j]-nodes[j-1])

def cubic(s,r,nodes=NODES):
    return sum(v*prod((s-y)/(x-y) for y in nodes if y!=x) for x,v in zip(nodes,r))

METHODS='fixed1 planned lin loglin logcub Pcub log16cub four16 four10 guard16'.split()
def replay(name,rows):
    samples=[]
    for i,(head,tail) in enumerate(rows):
        assert sum(n for n,_ in tail)==(50237 if name=='GPT2' else 99980)
        def R(s):
            return fsum(n*exp(x*s) for n,x in tail)
        def P(r,s):
            a=head[0]
            v=r*exp(-s*a)
            return v/(v+fsum(exp((x-a)*s) for x in head))
        r=list(map(R,NODES))
        a,b=encode(r),encode(r,True)
        data=restore(a)
        logs=[log(max(d,1/160000)) for d in data]
        probs=[round(P(d,s)*65535)/65535 for d,s in zip(r,NODES)]
        step=log1p(99980)/65535
        log16=[round(log1p(v)/step)*step for v in r]
        for s in [j/256 for j in range(128,257)]:
            raw=R(s)
            truth=P(raw,s)
            preds=[P(data[-1],1),P((floor(200*sqrt(raw)+.5)/200)**2,s),
                P(lerp(s,data),s),P(exp(lerp(s,logs)),s),P(exp(cubic(s,logs)),s),
                min(1.,max(0.,cubic(s,probs))),P(max(0.,exp(cubic(s,log16))-1),s),
                decode(head,a,s),decode(head,b,s)]
            preds.append(guarded(head,a,s,preds[4]))
            samples.append([(abs(v-truth)*100,i,s,truth,v) for v in preds])
    print(name,len(samples)//129,'rows; percentage points: median, p95, worst, failures, worst row, s, truth, prediction')
    for method,errors in zip(METHODS,zip(*samples)):
        seq=sorted(errors)
        v,i,s,y,z=seq[-1]
        print(f'{method:9s} {seq[len(seq)//2][0]:.6f} {seq[(95*len(seq)-1)//100][0]:.6f} {v:.6f} {sum(e[0]>1 for e in seq):4d} {i:3d} {s:.7f} {y:.7f} {z:.7f}')
        if method.startswith(('four','guard')):
            assert v<=.876

if __name__=='__main__':
    if '--real' in sys.argv:
        replay('GPT2',real())
    else:
        replay('stress',stress())
        replay('seed896351',synthetic())
