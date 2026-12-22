import numpy as np,itertools,functools
@functools.lru_cache(None)
def env(m):
    L=np.array(list(itertools.product(range(3),repeat=m)),dtype=np.int16)
    w=2.**(L==1).sum(1)
    A=L.cumsum(1); B=2*np.arange(1,m+1)-A
    return A,B,w
def transfer(Y,m):
    A,B,w=env(m)
    N=np.asarray(Y,dtype=int)
    c=2*np.arange(1,m+1)-N[np.minimum(A,len(Y)-1)]
    vals=np.arange(2*m+1)
    H=[]
    for d in (0,1):
        ix=(c.min(1)>d)
        R=np.max(B[ix,:,None]*((c[ix]-d)[:,:,None]<=vals),axis=1)
        H.extend(zip(R,w[ix]))
    return H
def profile(M):
    T=[(0,)*(M+1)]
    for j in range(1,M+1):T.extend((0,)+a for a in itertools.combinations_with_replacement(range(j+1),M) if a[-1]==j)
    return np.array(T,dtype=np.int16)
def step(Q,S,m):
    T=transfer(tuple(Q),m)
    F=np.zeros(len(S))
    for R,w in T:
        A,B,v=env(m)
        z=2*np.arange(1,m+1)-R[A]
        hh=np.clip((z[None,:,:]-S[:,np.minimum(B,len(Q)-1)]).min(2),0,2)
        F+=w*(hh@v)
    return F
def calc(m,k):
    S=profile(k)
    F=np.array([step(Q,S,m) for Q in S])
    cost=F[0,0]*F-np.outer(F[0],F[:,0])
    it,jt=np.unravel_index(cost.argmax(),cost.shape)
    print('m',m,k,'surv',F[0,0]/(4**(2*m)*4),'sym',np.max(abs(F-F.T)),'fail',cost.max()/F[0,0]**2,S[it],S[jt],flush=True)
if __name__=='__main__':
 for m,k in [(2,4),(3,4),(4,3),(5,2)]:calc(m,k)
