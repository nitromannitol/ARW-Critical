from intflow import law,flow
import numpy as np
import sys
from cov import kernel
from sym import sorted_stat
N=int(sys.argv[1])
if N>11:
    import cov
    from subprocess import run
    def hstat(P):
        import io
        S=str(len(P))+'\n'+' '.join(map(str,P.flatten()))+'\nthr 2\n'
        q=run(['work/stat','1e-14','24'],input=S.encode(),stdout=-1,check=True)
        H=np.loadtxt(io.BytesIO(q.stdout))
        return H[:,:-1],H[:,-1]
    import intflow
    intflow.stat=hstat
a=[None]+[law(n)/(n+1) for n in range(1,N+1)]
for n in range(3,N+1):
    u=a[n-1].reshape(2,-1).sum(0)-a[n-2]
    v=a[n].reshape(4,-1).sum(0)-a[n-1].reshape(2,-1).sum(0)
    print('n',n,flush=True)
    for q in [0,0.25,0.50,0.75,1.0,1.5]:
        c= ((n-1.)**(-q)-n**(-q))/(n**(-q)-(n+1.)**(-q)) if q else np.log(n/(n-1))/np.log((n+1)/n)
        z,y=flow(c*v-u)
        print(q,round(z,10),y if z>1e-8 else 'OK',flush=True)
