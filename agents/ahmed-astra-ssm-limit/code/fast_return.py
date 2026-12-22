from cov import *
import functools
@functools.lru_cache(None)
def seq(n):
    return np.array(list(itertools.product([0,1],repeat=n)))
def cdfs(P,source,exit,adds=(1,2,4),tol=1.e-7):
    n=len(P)
    X=seq(n)
    S=1-2*X
    k=1-P.sum(1)
    A=np.linalg.inv(np.eye(n)-S[:,:,None]*P)
    rst=(A@(S*k)[:,:,None])[:,:,0]
    limb=A[:,:,exit]*(S[:,exit]*k[exit])[:,None]
    F=lambda H:np.prod(np.where(X,H[...,None,:],1.),axis=-1)
    Y=F(rst)
    pi=np.linalg.solve(Y,np.eye(1,2**n)[0])
    m=n+max(adds)+1
    z=np.exp(2j*np.pi*(np.arange(m)+0.173)/m)
    H=rst+(z-1)[:,None,None]*limb
    Fz=F(H)
    B=np.linalg.solve(Fz.transpose((0,2,1)),np.ones(Fz.shape[:2]))*(Fz@pi)
    val=(H[:,:,source,None]**np.array(adds)*B[:,:,None]).sum(1)
    pmf=np.fft.fft(val,axis=0)/m/z[0]**np.arange(m)[:,None]
    if max(abs(pmf.imag.flatten()))>tol or np.min(pmf.real)<-tol:raise ValueError('inaccurate')
    return np.cumsum(pmf.real,axis=0)
def ex(kind,n):
    if kind=='lattice':return kernel([n+1])
    raw=np.exp(np.random.uniform(-4,4,size=(n+1,n+1)))
    if kind=='tree':raw=np.triu(raw,1)*(np.arange(n+1)[None,:]-np.arange(n+1)[:,None]==1)
    if kind!='directed':raw=raw+raw.T
    np.fill_diagonal(raw,0.)
    d=raw.sum(1)+np.exp(np.random.uniform(-4,4,size=n+1))
    if kind=='symmetric':d[:]=d.max()
    P=raw/d[:,None]
    P[0,n]=P[n,0]=0
    return P
if __name__=='__main__':
    np.random.seed(9873)
    print(cdfs(kernel([4]),0,0),flush=True)
    for kind in ['undirected','tree','symmetric','directed']:
        for n in (2,3,4,5,6):
            best=cnt=0
            for _ in range({2:300,3:2500,4:3000,5:400,6:50}[n]):
                P=ex(kind,n)
                try:
                    L=cdfs(P[:n,:n],0,0)
                    R=cdfs(P,0,0)
                except (ValueError,np.linalg.LinAlgError):continue
                cnt+=1
                diff=np.max(R[:-1]-L)
                if diff>best+1e-9:
                    best=diff
                    if best>1e-5:print(kind,n,'violation',diff,P.tolist(),L,R,flush=True);break
            print(kind,n,'best',best,cnt,flush=True)
            if best>1e-5:break
