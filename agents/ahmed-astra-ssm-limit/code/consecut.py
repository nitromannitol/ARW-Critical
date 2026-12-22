from pos import *
from sym import sym
def check(P):
    n=len(P);X,p,A,B,R=op(P)
    if min(p)<1e-10:raise ValueError("pi")
    G=np.linalg.inv(np.eye(n)-P)
    F=X@G
    U=(G[:,None,:]+F-A.transpose(0,2,1)@F)
    sign=1-2*X;k=1-P.sum(1)
    g0=np.linalg.inv(np.eye(n)[None,:,:]-sign[:,:,None]*P)
    val=(g0@(sign*k)[:,:,None])[:,:,0]
    fr=np.prod(np.where(X[None,:,:],val[:,None,:],1.),axis=-1)
    if np.linalg.cond(fr)>8e5:raise ValueError("cond")
    H1=0
    for i in range(n):
       pos=X[:,i]==1
       H1+=g0[:,i,:]*sign*(fr[:,~pos]@p[pos])[:,None]
    H1[0]=0
    H=-np.linalg.solve(fr,H1)
    v=G[:,None,:]*p[None,:,None]+(H-A@H)
    if U.min()<-1e-6 or v.min()<-1e-6:raise ValueError("min")
    C=np.einsum('iqj,lqj->ilj',U,v)
    K=np.einsum('iqj,iqj->ij',P@U.transpose(1,0,2) if False else np.einsum('ia,aqj->iqj',P,U),np.einsum('ia,aqj->iqj',P,v))
    Q=(P@G)
    R=np.arange(n)
    return (C[R,R]/(G**2+1e-12),K/(Q**2+1e-12),C/(G[:,None,:]*G[None,:,:]+1e-12))
if __name__=='__main__':
    np.random.seed(8871)
    for a in [.4,.75,.99,1.]:
        for n in [4,6,8]:
            try:C=check(kernel([n])*a)
            except ValueError:continue
            print('line',n,a,np.round([k[0,-1] for k in C[:2]],5),*[round(c.max(),6) for c in C])
    for path in (True,False,'dir'):
        for n in range(3,7):
            best=np.zeros(3); PP=[None]*3
            for j in range(1500 if n<6 else 500):
                if path=='dir':
                    P=np.random.random((n,n))**4
                    P/=P.sum(1)[:,None]+np.random.random((n,1))**2+.02
                else:P=sym(n,np.random.uniform(.3,4),np.random.rand()*.5 if j%2 else 0.,path)
                try:C=check(P)
                except ValueError:continue
                for i,c in enumerate(C):
                    if c.max()>best[i]:
                        best[i]=c.max();PP[i]=P.tolist(),np.unravel_index(c.argmax(),c.shape)
            print(path,n,best,flush=True)
            for i in range(2):
                if best[i]>1+1e-5:print(i,*PP[i])
