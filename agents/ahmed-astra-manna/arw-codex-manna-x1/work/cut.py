"""State-valued gain when one return is cut, using the toppling enumerator
of arw-codex-manna for thresholds and the Fable solver for ARW."""
from test import *
import collections
import scipy.sparse as sp,scipy.sparse.linalg as sl
sys.path.insert(0,'../arw-codex-manna/work')
from backward import build
def check(P,i,j,k):
    p=law(P,k)
    n=len(P);d=1.-P[i].sum()
    if k:
        h,H,ab,to,fr,pr,src,cnt=build(P,'SSM' if k==2 else 'thr',p,np.eye(n,dtype=int)[j:j+1])
        def mat(v):return sp.csc_matrix((v,(to,fr)),shape=(len(h),)*2)
        lu=sl.splu(sp.identity(len(h),format='csc')-mat(pr))
        x=lu.solve(h[:,0])
        b=lu.solve(mat(pr*(src==i)*cnt)@x)[ab]
        aa=x[ab]
    else:
        N=Net(P,rule('ARW'))
        init=collections.defaultdict(float)
        for z,r in p.items():
            for st,q in N.add_init(z,j).items():init[st]+=r*q
        _,b=N.absorb(init,marked={(i,n)},moment=True)
        H=N.stable;aa=N.absorb(init)[0]
    def weighted(e):
        Q=P.copy();Q[i,j]+=e
        z=law(Q,k)
        return np.linalg.det(np.eye(n)-Q)*np.array([z.get(tuple(y),0) for y in H])
    eps=min(d,P[i,j],.05)*.001
    def fd(e):return (weighted(e)-weighted(-e))/(2*e)
    err=d*(4*fd(eps)-fd(2*eps))/3+np.linalg.det(np.eye(n)-P)*b
    return max(abs(err)),max(abs(aa-np.array([p[tuple(y)] for y in H])))
for name,p,U,k,t in list(tests())+[('one',np.array([[.5]]),[0],2,np.zeros((1,1)))]:
    q=p.copy();q[U]=0;q[np.ix_(U,U)]=pair(p,U,t)
    err=np.max([check((p+q)/2,i,j,k) for i,j in zip(*np.where(p-q>1.e-12))],axis=0)
    print(name,err);assert max(err)<1.e-7
