from cov import *
from collections import defaultdict
from functools import lru_cache
def scan(P,batches,maxsteps=25):
    X,p=stat(P)
    n=len(P)
    m=p@X
    G=np.linalg.inv(np.eye(n)-P)
    Z=(0,)*n
    T=[[(irow,a) for irow,a in enumerate(list(row)+[1-np.sum(row)]) if a>0]for row in P]
    @lru_cache(None)
    def dest(s):
        if s==Z:return [(Z,1.)]
        i=next(i for i,a in enumerate(s) if a>0)
        u=list(s);u[i]-=1
        L=defaultdict(float)
        for x,v in dest(tuple(u)):
           for j,b in T[i]:
               y=list(x)+( [0] )
               y[j]+=1
               L[tuple(y[:n])]+=v*b
        return list(L.items())
    @lru_cache(None)
    def step(x,v):
        r=tuple((a+b)%2 for a,b in zip(x,v))
        s=tuple(a+b-c for a,b,c in zip(x,v,r))
        return r,s,dest(s)
    allres=[]
    for h in batches:
        law={(tuple(x),tuple(h)):b for x,b in zip(X.astype(int),p)}
        L=np.zeros(n)
        U=L.copy()
        d=np.array(h,dtype=float)
        frozen=L.copy()
        results=[]
        for t in range(maxsteps):
            new=defaultdict(float)
            for (x,v),b in law.items():
                r,s,sl=step(x,v)
                L+=b*np.array(s)
                for v1,b1 in sl:
                    a=b*b1
                    if v1==Z:frozen+=a*np.array(r)
                    else:new[r,v1]+=a
            law=new
            U+=d
            d=d@P
            diff=L-U
            # m_t-m=h + prev L @ P - L.
            act=frozen.copy()
            for (x,v),b in law.items():act+=b*np.array(x)
            results.append([*list(m-act),*list(diff),*list(diff@G)])
        allres.append(results)
    return np.array(allres)
def report(box):
    P=kernel(box);n=len(P)
    Z=scan(P,np.eye(n,dtype=int))
    print(box,flush=True)
    for t in range(3):
        R=Z[:,:,n*t:n*(t+1)]
        i,j,k=np.unravel_index(R.argmin(),R.shape)
        print(' test',t,'min',R[i,j,k],'h',i,'stage',j+1,'site',k,'by stage',np.round(R.min(axis=(0,2))[:12],6),flush=True)
if __name__=='__main__':
    for box in [[n] for n in range(2,8)]+[[2,2],[2,3]]:
        report(box)
