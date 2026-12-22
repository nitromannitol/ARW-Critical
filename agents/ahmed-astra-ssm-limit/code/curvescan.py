from sym import sorted_stat
from cov import kernel
import numpy as np
import sys
N=int(sys.argv[1])
w={n:sorted_stat(kernel([n])) for n in range(1,N+1)}
for m in range(1,min(7,N-2)):
    a={(l,r):w[n].reshape(2**l,2**m,2**r).sum((0,2)) for n in range(m,N+1) for l in range(n-m+1) for r in [n-l-m]}
    for exponent in [0,1]:
        b={(l,r):(l+r+m+1)**exponent*v for (l,r),v in a.items()}
        ix=[(l,r) for l,r in a if (l+1,r+1) in a]
        mixed=np.stack([b[l+1,r+1]-b[l+1,r]-b[l,r+1]+b[l,r] for l,r in ix])
        plain=np.stack([b[l+2,r]-2*b[l+1,r]+b[l,r] for l,r in ix])
        diag=np.stack([b[l+1,r+1]-(b[l+1,r]+b[l,r+1])*(1+exponent/(l+r+m+2))/2 for l,r in ix])
        dif=np.stack([b[l+1,r+1]-b[l,r+1] for l,r in ix])
        l2=np.stack([b[l+1,r+1]*b[l,r]-b[l+1,r]*b[l,r+1] for l,r in ix])
        for name,t in zip(['mixed','second','diag','first','logmix'],[mixed,plain,diag,dif,l2]):
            print(m,exponent,name,'empty %.7g %.7g full %.7g %.7g BOTH %d of %d'%(t[:,0].min(),t[:,0].max(),t[:,-1].min(),t[:,-1].max(),np.sum((t.min(0)<-1e-9)&(t.max(0)>1e-9)),t.shape[-1]))
            if m==1 and name=='mixed':
                print([(x,round(z,7)) for x,z in zip(ix,t[:,-1]) if x[0]<=x[1]])
