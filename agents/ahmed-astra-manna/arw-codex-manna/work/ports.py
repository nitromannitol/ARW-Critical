"""Complete stored particles to common exits in each of two networks.
Check full joint stochastic order by the supplied Strassen solver."""
from returns import *
from collections import defaultdict
def expose(law,L):
    N=L.shape[1]
    unit=np.eye(N,dtype=int)
    z=(0,)*N
    memo={(0,)*len(L):{z:1.}}
    def make(s):
        if s in memo:return memo[s]
        i=next(i for i,t in enumerate(s) if t)
        l=list(s);l[i]-=1
        a=defaultdict(float);q=L[i]
        for r,v in make(tuple(l)).items():
            a[r]+=v*max(0.,1-q.sum())
            for t in np.flatnonzero(q>0):
                x=list(r);x[t]+=1;a[tuple(x)]+=v*q[t]
        memo[s]=a
        return a
    d=defaultdict(float)
    for s,w in law.items():
        for a,v in make(tuple(s)).items():d[a]+=v*w
    return {r:v for r,v in d.items() if v>1.e-17}
def check(T,P,U,r,Q):
    k=np.maximum(0.,1-P.sum(1))
    V=list(range(len(P)))
    R=P.copy()
    R[U]=0;R[np.ix_(U,U)]=Q
    C=np.diag(k)[:,k>1.e-12]
    if C.shape[1]==0:raise ValueError
    p=pi(P,r);q=pi(R,r)
    n=expose(p,G(P)@C);m=expose(q,G(R)@C)
    small=expose(pi(Q,r),G(Q)@C[U]);u=expose(lib.marg(p,U),(G(P)@C)[U])
    def stats(m,n):
        d=lib.dominated(m,n)
        return np.array([d, (mean(n)-mean(m)).sum(), m.get((0,)*len(C.T),0.)-n.get((0,)*len(C.T),0.)])
    A=stats(m,n);B=stats(small,u)
    print(T,r,'ports',len(k[k>1.e-12]),'full deficit, mean gain, first tail',A,'old only',B,'min G gain',min(mean(p)@G(P)-mean(q)@G(R)))
    assert A[0]<1.e-11
if __name__=='__main__':
    for ex in itertools.chain(allcases(),symmetric_edge_cases()):check(*ex)
    check('one',np.array([[.5]]),[0],'SSM',np.zeros((1,1)))
    a=1/8
    T=np.array([[0,a,0,0],[1-a,0,a,0],[0,1-a,0,0],[0,0,0,0]])
    P=T.copy();P[0,3]=1-a;P[2,0]=a
    check('two destinations',P,[0,1,2,3],'SSM',T)
