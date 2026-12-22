from fast_return import *
def stationary(P):
    S=seq(len(P))
    signs=1-2*S
    R=np.linalg.solve(np.eye(len(P))-signs[:,:,None]*P,signs*(1-P.sum(1)))
    F=np.prod(np.where(S[None,:,:],R[:,None,:],1.),axis=-1)
    a=np.linalg.solve(F,np.eye(1,len(S))[0])
    if np.min(a)<-1.e-7:raise ValueError
    return a
def trdiff(P,i):
    A=np.delete(np.arange(len(P)),i)
    T=P[np.ix_(A,A)]+np.outer(P[A,i],P[i,A])/(1-P[i,i])
    return stationary(T)-stationary(P).reshape(2**i,2,-1).sum(axis=1).flatten()
@functools.lru_cache(None)
def upper(n):
    if n==0:return np.array([[0],[1]])
    H=upper(n-1)
    i,j=np.where((H[:,None]<=H[None,:]).all(2))
    return np.hstack((H[i],H[j]))
def candidate(n,kind):
    P=ex(kind,n-1)
    if kind=='tree':return P
    if kind=='symmetric' and np.random.rand()<.5:
        P=np.triu(P,1)
        P=P+P.T
        P=P/(P.sum(1).max()+.001)
    return P
def test(seed=3408):
    np.random.seed(seed)
    for kind in ['tree','undirected','symmetric','directed']:
        for n in (3,4,5):
            best=0
            for _ in range(3000):
                P=candidate(n,kind)
                i=np.random.randint(0,n)
                try:w=trdiff(P,i)
                except (ValueError,np.linalg.LinAlgError):continue
                u=w@seq(n-1)
                v=upper(n-1)@w
                if min(v)<best:
                    best=min(v)
                    if best< -1.e-5:
                        print(kind,n,i,best,'mean',u.tolist(),'event',np.nonzero(upper(n-1)[v.argmin()])[0].tolist(),P.tolist(),flush=True)
                        break
            print('done',kind,n,best,flush=True)
if __name__=='__main__':test()
