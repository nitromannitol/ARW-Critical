from splitref import *
from reflect import matrices,seq
from functools import lru_cache
def fit(n,refl=True,stop=False):
 P=kernel([n]);P[0,0]+=.5*refl
 X=seq(n);Y=X.sum(1)
 if refl:p=rev(ref(n))
 else:p=law(n)/(n+1)
 A=matrices(P)[-1]
 r=np.eye(len(p));ar=[]
 for k in range(1,14):
    r=A@r
    u=r*p[None,:]
    V=np.empty((n+1,len(p)))
    for i in range(n+1):
       V[i]=u[:,Y==n-i].sum(1)
    V=np.cumsum(V,axis=0)
    for b in range(-n+1,n+1):
       y=V[np.maximum(n-Y-b,0),np.arange(len(p))] if b>=0 else V[np.minimum(n-Y-b,n),np.arange(len(p))]
       y[n-Y-b<0]=0
       d=(y-y.sum()*p).reshape(-1,2).sum(1)
       ar.append((k,b,d))
 x=[]
 for k,b,d in sorted(ar,key=lambda z: -(z[2]@X[::2,:-1]).max()):
    if (d@X[::2,:-1]).max()>1.e-9:
        return ('mean',k,b,d@X[::2,:-1])
    if d.min()>=-1.e-10 or d.max()<=1.e-10:continue
    a,event=flow(d)
    if a>1.e-8:return ('full',k,b,a,event)
 return 'OK'
if __name__=='__main__':
 for refl in (True,):
    for n in range(2,9):
        print(n,refl,fit(n,refl),flush=True)
