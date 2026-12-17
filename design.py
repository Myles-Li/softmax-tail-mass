"""Optional search only. Writes candidate table to stdout, never edits the certificate."""
import os
for name in ('OPENBLAS_NUM_THREADS','BLIS_NUM_THREADS','OMP_NUM_THREADS',
             'VECLIB_MAXIMUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[name]='1'
import warnings
import numpy as np
from scipy.optimize import linprog, OptimizeWarning

def design():
    j=(64,80,112,128)
    u=np.linspace(0.,48.,481)
    basis=np.exp(-np.outer(u,np.array(j)/128))
    for k in range(64,129):
        if k in j:
            yield [100000000*int(o==k) for o in j]
            continue
        target=np.exp(-(k/128)*u)
        scale=3*target+15/99980
        # The small search uses 15/99980 in the denominator.
        A=basis/scale[:,None]
        E=(.0057*basis+.0057/99980)/scale[:,None]
        Y=target/scale
        G=np.block([[A+E,-A+E],[-A+E,A+E]])
        with warnings.catch_warnings():
            warnings.filterwarnings('ignore',message='Unrecognized options detected',category=OptimizeWarning)
            opt=linprog([0.]*8+[1.],A_ub=np.c_[G,-np.ones(len(G))],
                        b_ub=np.r_[Y,-Y],method='highs',options={'threads':1})
        if not opt.success:
            raise ValueError(opt.message)
        yield [round(float(v)*10**8) for v in opt.x[:4]-opt.x[4:8]]

if __name__=='__main__':
    for row in design():
        print(*row)
