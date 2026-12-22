"""Signed list coupling. Exactly one unit demand, compare success and
support tests by first-hit walks, and with marked exit counts for zero-demand rows."""
from returns import *
from lists import avoid
def success(T,p,x,omit=()):
    # success with all lists avoiding every site in omit; x itself allowed
    if x in omit:raise ValueError('hole excluded')
    V=[i for i in range(len(T)) if i not in omit]
    W=[i for i in V if i!=x]
    g=G(restrict(T,V))
    k=1.-T.sum(1)
    a=np.zeros(len(T));a[V]=g@k[V] # exits before hitting omitted set
    b=np.zeros(len(T));b[W]=G(restrict(T,W))@k[W]
    tx=np.zeros(len(T));tx[V]=g[:,V.index(x)]/g[V.index(x),V.index(x)]
    u=0.
    for h,w in p.items():
        filled=0.;empty=1.
        for i,m in enumerate(h):
            for k in range(m):
                filled=filled*a[i]+empty*tx[i]
                empty=empty*b[i]
        u+=filled*w
    return np.linalg.det(np.eye(len(T))-T)*np.linalg.det(g)*u
def tests(T,P,U,r,Q):
    l=pi(P,r);s=pi(Q,r)
    gains=[];rows=[];sanity=[]
    for i,x in enumerate(U):
        v=success(P,l,x);w=success(Q,s,i)
        gains.append(v-w)
        sanity.append(abs(v-(1-G(P)[x,x]*avoid(P,l,[x],0))))
        for j,y in enumerate(U):
            if i==j:continue
            rows.append(v-success(P,l,x,(y,))-w+success(Q,s,i,(j,)))
    print(T,r,'min hit %.7g, min simultaneous hit + nonempty row %.7g, discrepancy %.4g'%(min(gains),min(rows or [0]),max(sanity)),flush=True)
    assert np.isfinite(gains+rows).all() and min(gains+rows)>-1.e-10 and max(sanity)<1.e-10
if __name__=='__main__':
    for row in itertools.chain(allcases(),symmetric_edge_cases()):tests(*row)
    tests('one',np.zeros((1,1)),[0],'SSM',np.zeros((1,1)))
    for n in [4,5,6,7]:
        a=1./12;P=a*np.eye(n,k=1)+(1-a)*np.eye(n,k=-1);P[-1]=0;P[-1,0]=a
        tests('biased'+str(n),P,list(range(n-1)),'SSM',P[:-1,:-1])
