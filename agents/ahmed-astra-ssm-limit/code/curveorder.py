from sym import sorted_stat
from trace_screen import upper,seq
from cov import kernel
import numpy as np
import sys
N=int(sys.argv[1])
w={n:sorted_stat(kernel([n])) for n in range(1,N+1)}
for m in range(1,6):
    a={(l,r):w[n].reshape(2**l,2**m,2**r).sum((0,2)) for n in range(m,N+1) for l in range(n-m+1) for r in [n-l-m]}
    for exponent in [0,1]:
        b={(l,r):(l+r+m+1)**exponent*v for (l,r),v in a.items()}
        ix=[(l,r) for l,r in a if (l+1,r+1) in a]
        mixed=np.stack([b[l+1,r+1]-b[l+1,r]-b[l,r+1]+b[l,r] for l,r in ix])
        plain=np.stack([2*b[l+1,r]-b[l+2,r]-b[l,r] for l,r in ix])
        diag=np.stack([b[l+1,r+1]-(b[l+1,r]+b[l,r+1])*(1+exponent/(l+r+m+2))/2 for l,r in ix])
        sym=np.stack([(b[l+1,r]+b[l,r+1])/2-(1+exponent/(l+r+m+1))*b[l,r] for l,r in ix])
        for name,t in zip(['mixed','concave','diag','sym'],[mixed,plain,diag,sym]):
            M=t@upper(m).T
            neg=M.min(1)<-1e-9
            if any(neg):
                worst=M.min(1).argmin()
                print(m,exponent,name,'min %.7g at'%(M.min()),ix[worst],'test',np.where(upper(m)[M[worst].argmin()])[0],'other pairs',[ix[u] for u in np.where(neg)[0]])
            else:print(m,exponent,name,'OK')
