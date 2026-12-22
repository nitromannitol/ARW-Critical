from trace_screen import *
def sym(n,scale=4,loop=0.,path=True):
    w=np.exp(np.random.uniform(-scale,scale,size=(n,n)))
    w=np.triu(w,1)
    if path:w=w*(np.arange(n)[None,:]==np.arange(n)[:,None]+1)
    w=w+w.T
    d=w.sum(1)+np.exp(np.random.uniform(-2*scale,scale,size=n))
    P=w/np.maximum(d[:,None],d[None,:])
    if loop:P+=np.diag((1-P.sum(1))*np.random.rand(n)*loop)
    return P
def sorted_stat(P):
    x,p=stat(P)
    return p[np.argsort(x@(2**np.arange(len(P))[::-1]))]
def test():
    np.random.seed(24)
    for loop in (0.,.99):
        for n in [4,5,6,7]:
            best=0.
            for j in range({4:30000,5:15000,6:4000,7:500}[n]):
                P=sym(n,np.random.uniform(1,5),loop,bool(j%3))
                i=np.random.randint(n)
                try:w=trdiff(P,i)
                except (ValueError,np.linalg.LinAlgError):continue
                Z=seq(n-1)
                v=upper(n-1)@w if n<=5 else np.r_[(Z.T@(w[:,None]*Z)).flatten(), -((1-Z).T@(w[:,None]*(1-Z))).flatten()]
                if min(v)<best-1.e-8:
                    try:
                        A=np.delete(np.arange(len(P)),i)
                        T=P[np.ix_(A,A)]+np.outer(P[A,i],P[i,A])/(1-P[i,i])
                        if np.max(abs(w-(sorted_stat(T)-sorted_stat(P).reshape(2**i,2,-1).sum(axis=1).flatten())))>5e-8:continue
                    except Exception:continue
                    best=min(v)
                    if best< -1.e-7:
                        print('sym',loop,n,i,best,'mean', (w@Z).tolist(),P.tolist(),flush=True)
                        break
            print('done',loop,n,best,flush=True)
if __name__=='__main__':test()
