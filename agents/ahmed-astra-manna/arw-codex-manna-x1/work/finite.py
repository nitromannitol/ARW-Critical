"""Finite cut. Check the whole-state relation by evaluating the crossing
measure from a stationary smaller avalanche, including the delayed returns.
Threshold routing uses arw-codex-manna/work/backward.py."""
from test import *
import collections
import scipy.sparse as sp,scipy.sparse.linalg as sl
sys.path.insert(0,'../arw-codex-manna/work')
from backward import build
def check(r,i,j,k,delta):
    q=r.copy();q[i,j]-=delta
    n=len(q);p=law(q,k);upper=law(r,k)
    states=list(p)
    def relabel(H,a):return {tuple(h):w for h,w in zip(H,a)}
    def avalanche(m,pi,mark,depth):
        if k:
            h,H,ab,to,fr,pr,src,cnt=build(m,'SSM' if k==2 else 'thr',pi,np.eye(n,dtype=int)[j:j+1])
            def mat(v):return sp.csc_matrix((v,(to,fr)),shape=(len(h),)*2)
            from math import factorial as fac
            a=cnt*(src==i)
            w=mark/(1.-m[i].sum()) if mark else 0.
            coef=lambda s:np.array([fac(b)/fac(s)/fac(b-s)*w**s*(1-w)**(b-s) if b>=s else 0 for b in range(k+1)])[a]
            lu=sl.splu(sp.identity(len(h),format='csc')-mat(pr*coef(0)))
            mats=[mat(pr*coef(s)) for s in range(1,k+1)]
            X=[lu.solve(h[:,0])]
            for _ in range(depth):X.append(lu.solve(sum(T@v for T,v in zip(mats,X[::-1]))))
            return [relabel(H,y[ab]) for y in X]
        N=Net(m,rule('ARW'));init=collections.defaultdict(float)
        for z,v in pi.items():
            for st,w in N.add_init(z,j).items():init[st]+=v*w
        a=N.absorb(init,marked={(i,n)},kmax=depth) if mark else N.absorb(init)
        if mark:
            w=mark/(1.-m[i].sum())
            B=np.array([np.pad(np.polynomial.polynomial.polypow([1.-w,w],u),(0,depth+1-len(np.polynomial.polynomial.polypow([1.-w,w],u)))) for u in range(depth+1)])
            a=B.T@np.array(a)
        return [relabel(N.stable,v) for v in a]
    L=n*((k or 2)-1)+1
    F=avalanche(q,p,delta,L)
    v=lambda a:np.array([a.get(y,0.) for y in states])
    z=np.zeros(len(states))
    for u in range(L,0,-1):
        if max(z)>2.e-16:z=v(avalanche(r,dict(zip(states,z)),0.,0)[0])
        z+=sum(v(f) for f in F[u:])
    ratio=np.linalg.det(np.eye(n)-r)/np.linalg.det(np.eye(n)-q)
    return max(abs(v(p)-z-ratio*v(upper))),1-ratio
for name,p,U,k,t in list(tests())+[('one',np.array([[.5]]),[0],2,np.zeros((1,1)))]:
    q=p.copy();q[U]=0;q[np.ix_(U,U)]=pair(p,U,t)
    err=np.max([check(p,i,j,k,p[i,j]-q[i,j]) for i,j in zip(*np.where(p-q>1.e-12))],axis=0)
    print(name,err);assert err[0]<1.e-9
