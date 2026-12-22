from gradscan import *
def check(P):
    n=len(P)
    X,G,v,C,pi,grad,R,L=spec(P,np.arange(n))
    D=-np.einsum('sa,sj,si->aji',C[:,1:],1-v,R)
    ref=G.T[:,:,None]*G[:,None,:]/np.diag(G)[:,None,None]
    p=pi@X
    if np.min(pi)<1.e-8:raise ValueError
    denom=ref*p[:,None,None]
    est=np.einsum('sa,sj,si->aji',abs(C[:,1:]),1-v,abs(R))
    z=D/(denom+1e-11*est+1e-10)
    W,i,j=np.unravel_index(z.argmax(),z.shape)
    return z[W,i,j],int(W),int(i),int(j),p[W],D[W,i,j],ref[W,i,j]
def rand(n,a,mode):
    T=np.exp(np.random.uniform(-a,a,(n,n+1)))
    T[:,-1]*=.4
    if mode%2:T[:,:n]*=1-np.eye(n)
    if mode>=2:T[:,:n]+=T[:,:n].T
    if mode>=4:T[:,:n]*=abs(np.arange(n)[:,None]-np.arange(n))<=1
    return T[:,:n]/T.sum(axis=1)[:,None]
if __name__=='__main__':
 np.random.seed(838)
 for mode in [1,0,3,2,5,4]:
    for n in [3,4,5]:
        best=-1
        for j in range(8000):
            P=rand(n,np.random.uniform(1.,9.),mode)
            try:R=check(P)
            except Exception:continue
            if R[0]>best:
                if R[0]>1.001:
                    try:
                        if not valid(P,(R[0],R[1],R[2],R[3],R[4],-R[5],R[6]),False):continue
                    except Exception:continue
                    print('bad',mode,n,R,P.tolist(),flush=True)
                    best=R[0];break
                best=R[0]
        print('done',mode,n,best,flush=True)
