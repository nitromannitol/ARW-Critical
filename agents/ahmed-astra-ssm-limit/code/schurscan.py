from schur import *
from fast_return import ex
def sample(kind,n):
 if kind=='cube':
    return kernel([n//2,2])
 if kind=='path':return kernel([n])
 if kind=='reflect':
    p=kernel([n]);p[0,0]+=.5;return p
 if kind=='ring':
    p=kernel([n]);p[0,n-1]=p[n-1,0]=.49;return p
 p=ex(kind,n-1)
 if kind=='directedfull':
    p=np.exp(np.random.uniform(-3,3,(n,n)))
    p=p/(p.sum(1)+np.random.exponential(size=n))[:,None]
 return p
np.random.seed(1337)
for kind in ('reflect','ring','cube','directed','directedfull','symmetric','tree','undirected','path'):
 best=np.zeros(6); seen=np.zeros(6)
 for n in (4,6,8):
    X=seq(n)
    T=(2*(1-X)+1j*0.)[None]
    powers=np.prod(np.where(X[:,None,:],T,1.),axis=-1)
    for i in range({4:1200,6:700,8:60}[n]):
        P=sample(kind,n)
        z=.9998*np.exp(2j*np.pi*np.random.rand(n))
        if i%4==2:z[:]=z[0]
        if i%4==3:z=.999999*np.exp(1j*.16*np.random.randn(n))
        try:v,p,_=calc(P,z)
        except Exception:continue
        allv=powers@p
        w=np.array([max(abs(2*v)),max(abs(1-2*v)),max(abs(1-4*v)),max(abs(allv)),max(abs(1-2*allv)),max(abs(1-allv))])
        if np.max(w)>1e4:continue
        if ((w>1.0005)&(seen==0)).any():
            print('counter?',kind,n,w,P.tolist(),z.tolist(),flush=True)
            seen[w>1.0005]=1
        best=np.maximum(best,w)
 print('result',kind,best,flush=True)
