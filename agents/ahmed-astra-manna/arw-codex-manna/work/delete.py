"""Infinitesimal list deletion, checked on all singleton height events.
For a stationary j-addition xi -> eta, X exits at i, k killing at i,
take the reversed avalanche with weight X/k + (G^T eta)_i. Net flow
on pile laws agrees with an independent centered difference of the solvers."""
from returns import *
from backward import build
import scipy.sparse as sp,scipy.sparse.linalg as sl
from collections import defaultdict
sys.path.insert(0,'inputs/round2-fable')
from engine import Net
def checkone(P,i,j,r):
    n=len(P);p=pi(P,r)
    g=G(P)[:,i];k=1.-P[i].sum()
    if r=='ARW':
        N=Net(P,rule(r))
        init=defaultdict(float)
        for s,v in p.items():
            for st,pr in N.add_init(s,j).items():init[st]+=pr*v
        st,x0,fr,to,pr,tags=N._explore(init)
        x=np.zeros(len(st))
        for l,y in x0.items():x[l]=y
        t=np.array([int(u==i and v==n) for u,v in tags])
        ab=np.array([l for l,s in enumerate(st) if sum(s[1])==0]);hs=np.array([st[l][0] for l in ab])
    else:
        x,hs,ab,to,fr,pr,src,cmark=build(P,r,p,np.eye(n,dtype=int)[j:j+1])
        x=x[:,0];t=cmark*(src==i)
    def mat(v):return sp.csc_matrix((v,(to,fr)),shape=(len(x),)*2)
    lu=sl.splu(sp.identity(len(x),format='csc')-mat(pr))
    f=lu.solve(x)
    # occupation from each start is obtained by one adjoint solve
    out=np.zeros_like(x);out[ab]=hs@g
    w=lu.solve(mat(pr*t/k).T@np.ones_like(x)+out,'T')
    tail=lu.solve(mat(pr*t/k)@f)[ab]+f[ab]*(hs@g)
    d=defaultdict(float)
    for h,z in zip(hs,tail):d[tuple(h)]-=z
    if r=='ARW':
        ix={s:a for a,s in enumerate(st)}
        for h,z in p.items():d[h]+=z*sum(w[ix[s]]*v for s,v in N.add_init(h,j).items())
    else:
        for h,m in zip(p,w):d[h]+=p[h]*m
    # Check the transfer formula against stationarity and numerical differentiation
    law={tuple(h):v for h,v in zip(hs,f[ab])}
    assert max(abs(law.get(h,0.)-v) for h,v in p.items())<1.e-10
    eps=min(k,P[i,j],.05)*.0005
    def fd(e):
        A=P.copy();A[i,j]+=e
        B=P.copy();B[i,j]-=e
        a,b=pi(A,r),pi(B,r)
        return np.array([(a.get(h,0)-b.get(h,0))/(2*e) for h in d])
    D=(4*fd(eps)-fd(2*eps))/3
    R=max(abs(D-np.array(list(d.values()))))*k
    return R,abs(sum(d.values()))*k
def check(T,P,U,r,Q):
    A=P.copy()
    A[U]=0;A[np.ix_(U,U)]=Q
    z=[checkone(.5*(P+A),i,j,r) for i,j in zip(*np.where(P-A>1.e-12))]
    print(T,r,len(z),'edges, max abs errors (k times derivative, conservation)',np.max(z,axis=0),flush=True)
    assert np.max(z)<1.e-6
if __name__=='__main__':
    for ex in itertools.chain(allcases(),symmetric_edge_cases()):check(*ex)
    check('one',np.array([[.5]]),[0],'SSM',np.zeros((1,1)))
