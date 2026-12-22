from cov import *
from functools import lru_cache
def sorted_stat(P):
 H,p=stat(P)
 return p[np.argsort(H@(1<<np.arange(len(P))))]
@lru_cache(None)
def W(n):
 return ((np.arange(1<<n)[:,None]&(1<<np.arange(n)))>0).sum(1)
def check(P,p=None,ids=None):
 n=len(P)
 if p is None:p=sorted_stat(P)
 if ids is None:ids=range(n)
 out=np.full(6,np.inf);xx=[]
 for x in ids:
    I=np.delete(np.arange(n),x)
    Q=P[I][:,I]+P[I,x,None]*P[x,I]/(1-P[x,x])
    r=sorted_stat(Q)
    z=p.reshape(-1,2,2**x).transpose(1,0,2).reshape(2,-1)
    w=W(n-1);s=z[0];t=z[1]
    ratio=s/r
    a=lambda y,u=y if False else 0:(y@w)/y.sum()+u
    rise=np.max([np.diff(ratio.reshape(-1,2,2**j),axis=1).max()for j in range(n-1)])
    H=np.array([0.,.05,.5,1.,3.])
    L=np.array([np.exp(h*w)for h in H])
    M=lambda r:(L@(w*r))/(L@r)
    u=M(s);v=M(t);r0=M(r)
    e=np.array([-rise,(r0-u).min(),(v+1-r0).min(),(v+1-u).min(),(v+.5-r0).min(),(r0+.5-u).min()])
    out=np.minimum(e,out);xx.append(e)
 return out,np.argmin(xx,0)
for n in range(2,12):
 P=kernel([n])
 out,i=check(P,ids=range((n+1)//2))
 print(n,np.round(out,7),i,flush=True)
