from sand_curvature import *
from functools import lru_cache
@lru_cache(None)
def upsets(n):
    if n==0: return np.array([[0],[1]])
    H=upsets(n-1)
    i,j=np.nonzero(np.all(H[:,None,:]<=H[None,:,:],axis=2))
    return np.concatenate([H[i],H[j]],axis=1)
def samples(P,ps):
    n=len(P)
    G=np.linalg.inv(np.eye(n)-P)
    B=(np.arange(1<<n)[:,None]>>np.arange(n))&1
    q=np.linalg.solve(np.eye(n)-P+2*P[None,:,:]*B[:,:,None],2*B[:,:,None])[:,:,0]
    W=np.ones((1,1<<n))
    for col in q.T: W=np.concatenate((W,W*(1-col)),axis=0)
    W1=np.linalg.inv(W)
    X=np.exp(-np.array(ps)[:,None]*np.sum(q,axis=1))
    mu=X@W1
    st=W1[0]
    delta=(-X[:,None,:]*q.T[None,:,:])@W1
    if np.max(abs(W1))>1.e8 or st.min()<-1e-10:return None
    return q,mu,st,delta
def minflow(m):
    r=m
    for a in range(1,m.shape[-1]):
        if a&(a-1):continue
        u=np.arange(m.shape[-1])
        b=u[(u&a)==0]
        neg=np.minimum(r[...,b],0)
        r[...,b]-=neg
        r[...,b+a]+=neg
    return r.min()
def gen(n,N,seed=100):
    rng=np.random.default_rng(seed)
    H=upsets(n).T[:,1:-1] if n<6 else None
    ps=[.3,.65,.85,1.1,1.6,3.]
    mn=0
    for idx in range(N):
       P=random_net(n,rng,idx%2)
       ret=samples(P,ps)
       if ret is None: continue
       q,mu,st,delta=ret
       if n<6:
          out=delta@H
          if out.min()<mn-1.e-7:
               mn=out.min()
               i,j,k=np.unravel_index(out.argmin(),out.shape)
               print(idx,ps[i],j,mn,P,H[:,k],flush=True)
       else:
          z=(np.arange(1<<n)[:,None]>>np.arange(n))&1
          out=np.concatenate([delta@z,delta@((z@z.T)==z.sum(axis=1))],axis=2)
          if out.min()<mn-1.e-7:
               mn=out.min()
               i,j,k=np.unravel_index(out.argmin(),out.shape)
               print(idx,ps[i],j,mn,P,k,flush=True)
    print(n,N,mn,flush=True)

