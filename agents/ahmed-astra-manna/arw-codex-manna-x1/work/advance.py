"""Solve for a kernel deciding H before fresh sends. One mass per (external state, old height, kept height)."""
from test import *
from trace import trace
import flow, mixed
from scipy.optimize import linprog
def advance(slices,T,v,mu,s):
    m,n=slices.shape
    assert np.allclose(T@np.ones(n),1,atol=1.e-12)
    # Binary case fixed uniquely since choosing H=1 forces no release.
    if m==2:
        high=mu[1]*v
        residual=slices[1]-high
        err=max(0,-min(residual),max(abs(slices[0]+residual@T-v*mu[0])))
    else:
        kl=[(h,l) for h in range(m) for l in range(h+1)]
        A=np.zeros((2*m*n,len(kl)*n))
        for j,(h,l) in enumerate(kl):
            A[h*n:(h+1)*n,j*n:(j+1)*n]=np.eye(n)
            A[(m+l)*n:(m+l+1)*n,j*n:(j+1)*n]=np.linalg.matrix_power(T,h-l).T
        b=np.concatenate((slices.ravel(),np.outer(mu,v).ravel()))
        # Remove redundant equalities by pivoting rows, then check every equation.
        import scipy.linalg
        q,r,ind=scipy.linalg.qr(A.T,pivoting=True)
        sel=ind[:np.sum(np.abs(np.diag(r))>1e-12)]
        c=np.zeros(A.shape[1])
        y=linprog(c,A_eq=A[sel],b_eq=b[sel],method='revised simplex',options={'tol':1.e-11})
        assert y.success,y.message
        err=max(-min(y.x),max(abs(A@y.x-b)))
    assert err<1e-9,err
    return err
if __name__=='__main__':
    flow.check=mixed.check=advance
    for name,p,U,k,t in tests():
        for mat in ([t,p] if t is not None else [p]):
            x=(len(p)-1 if t is not None else next(i for i in range(len(p)) if i not in U))
            print(name,x,flow.flow(mat,k,x))
    print('singleton',flow.flow(np.zeros((1,1)),2,0))
    rng=np.random.default_rng(550)
    errs=[]
    for z in range(48):
        n=2+z%2;p=rng.dirichlet(np.ones(n+1),size=n)[:,:n]
        ks=[rule('chain',K=np.array([list(rng.dirichlet([.7]*(min(i+2,3))))+[0]*max(1-i,0) for i in range(3)])) for _ in range(n)]
        if z%4<2:ks[0]=rule('SSM' if z%4==0 else 'ARW')
        errs.append(mixed.run(p,ks,z%n))
    print('mixed',len(errs),max(errs))
