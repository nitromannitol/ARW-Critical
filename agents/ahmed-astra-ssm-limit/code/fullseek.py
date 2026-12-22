from fullgrad import *
import mpgrad
def high(P,R):
    x,i,j=R[1:4]
    v,d,r,t=map(float,mpgrad.gradient(P,x,i,j))
    return d/(v*r)
def checkall(P):
    n=len(P)
    X,G,v,C,pi,grad,R,L=spec(P,np.arange(n))
    D=-np.einsum('sa,sj,si->aji',C[:,1:],1-v,R)
    ref=G.T[:,:,None]*G[:,None,:]/np.diag(G)[:,None,None]
    p=pi@X
    if np.min(pi)<1.e-7:raise ValueError
    denom=ref*p[:,None,None]
    est=np.einsum('sa,sj,si->aji',abs(C[:,1:]),1-v,abs(R))
    z=D/(denom+1e-9*est+1e-8)
    W,I,J=np.indices(z.shape)
    z[(W==J)|(W==I)]=-1.
    w=np.diag(G)-1
    score=(z-1)/np.maximum(.0001,w[:,None,None]/(w[:,None,None]+1))
    W,i,j=np.unravel_index(score.argmax(),score.shape)
    return z[W,i,j],int(W),int(i),int(j),p[W],D[W,i,j],ref[W,i,j],score[W,i,j]
def hill(n,mode,r):
 best=-np.inf
 p=np.exp(np.random.uniform(-r,r,(n,n+1)))
 m=np.ones((n,n+1))
 if mode%2:m[:,:n]=1-np.eye(n)
 if mode>=4:m[:,:n]*=abs(np.arange(n)[:,None]-np.arange(n))<=1
 elif mode<2:m[:,:n]*=(np.random.rand(n,n)<.8)
 p0=p
 for t in range(130):
    if t:
       p=p0.copy()
       a,b=np.random.randint(n),np.random.randint(n+1)
       p[a,b]*=np.exp(np.random.uniform(-1.,1.)*np.random.rand()*4)
       if a==b and mode%2:continue
    S=p*m
    if mode>=2:S[:,:n]+=S[:,:n].T
    P=S[:,:n]/S.sum(1)[:,None]
    if max(P.sum(1))>1.-1.e-5:continue
    try:R=checkall(P)
    except Exception:continue
    if R[-1]>best:
        if R[0]>1.0000005:
            try:q=high(P,R)
            except Exception:continue
            if q>1.00000001:
                print('verified',q,mode,n,R,P.tolist(),flush=True)
                return True
            continue
        if R[0]>1:continue
        best=R[-1];p0=p.copy()
 return False
if __name__=='__main__':
 np.random.seed(1932)
 for n in [3,4,5]:
    for mode in [1,0,5,3,4,2]:
        for k in range(170):
            if hill(n,mode,np.random.uniform(1,5)):break
        print('done',mode,n,k,flush=True)
