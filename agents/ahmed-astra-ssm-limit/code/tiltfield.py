exec(open('work/rankseek.py').read().split('np.random.seed(4385)')[0])
import intflow
from functools import lru_cache
@lru_cache(None)
def sets(n):
 if n==0:return np.array([[0],[1]],np.float64)
 z=sets(n-1)
 a,b=np.where(np.all(z[:,None,:]<=z[None,:,:],axis=2))
 return np.hstack([z[a],z[b]])
def tests(p,n,field):
 p=p*np.exp(seq(n)@field)
 S=seq(n);y=S.sum(1)
 T=np.array([0.,.1,.3,.5,1.,1.5,2.,3.,4.,6.,8.])
 q=p[None,:]*np.exp(T[:,None]*y)
 q=q/q.sum(1)[:,None]
 z=(y-(q@y)[:,None])*q
 if n<=5:
   h=sets(n)
   for j,v in enumerate([z,q-q[:1]]):
     diff=v@h.T
     if diff.min()<-1e-8:
        a,b=np.unravel_index(diff.argmin(),diff.shape)
        return [j,diff[a,b],T[a],np.flatnonzero(h[b]).tolist()]
 else:
   for j,v in enumerate([z[0],z[4],q[4]-q[0]]):
     d,A=intflow.flow(-v)
     if d>1e-7:return [j,d,A]
np.random.seed(1177)
for kind in ['path','looppath','sym','loop','directed','reversible']:
 for n in range(3,8):
    total=0
    for it in range([0,0,0,300,500,1500,50,20][n]):
        P=extreme(n,np.random.uniform(.3,5),'path'in kind,'loop'in kind,it%2) if kind not in ('directed','reversible') else ex(kind,n-1)
        try:p=stationary(P)
        except Exception:continue
        if p.min()<1e-9:continue
        total+=1
        field=np.random.uniform(-8,8,size=n);x=tests(p,n,field)
        if x is not None:
            try:s=sorted_stat(P)
            except Exception:continue
            r=tests(s,n,field)
            if r is not None:
                print(kind,n,r,field,P.tolist(),flush=True)
                break
    print(kind,n,total,flush=True)
