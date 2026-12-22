"""Output probabilities and one-sided log moment bounds for local patterns.
Generator is exact up to the stationary solver's floating-point tolerances."""
from returns import *
def pword(p,w):
    H=np.array(list(p)); a=np.array(list(p.values())); k=len(w)
    t=np.array([(H[:,i:i+k]==w).all(axis=1) for i in range(H.shape[1]-k+1)]).astype(float)
    return t@a,t.sum(0),a
def check(T,P,U,r,Q):
    # bisection product comparison, checking block-local tilted partition sums
    V=sorted(set(range(len(P)))-set(U))
    if not V: V=[len(P)-1]; U=list(range(len(P)-1));Q=restrict(P,U)
    det=lambda P:np.linalg.det(np.eye(len(P))-P)
    p=pi(P,r);A=pi(Q,r);B=pi(restrict(P,V),r)
    errs=[]
    for t in [-.8,.8]:
        w=lambda H:np.exp(t*(sum(H)+sum(H[i]*H[i+1] for i in range(len(H)-1))))
        Z=lambda d:sum(w(h)*x for h,x in d.items())
        lhs=det(P)*sum(x*w([h[i] for i in U])*w([h[i] for i in V]) for h,x in p.items())
        rhs=det(Q)*Z(A)*det(restrict(P,V))*Z(B)
        errs.append(lhs/rhs-1)
    # relative entropy to the product of stationary piece laws
    val=sum(v*np.log(v/(A[tuple(h[i] for i in U)]*B[tuple(h[i] for i in V)])) for h,v in p.items() if v>0)
    cost=np.log(det(Q)*det(restrict(P,V))/det(P))
    assert val<=cost+1.e-10
    print(T,r,'largest relative excess',max(errs),'entropy',val,'cost',cost,flush=True)
    assert max(errs)<1.e-10
if __name__=='__main__':
    for row in itertools.chain(allcases(),symmetric_edge_cases()):check(*row)
    print('one site SSM no split')
    for n in range(2,12):
        p=pi(path(n));a,c,v=pword(p,[0,0]);b,h,_=pword(p,[1,1])
        i=(n-2)//2
        print(n,'n^2 fourth %.8g'%(n*n*(v@(c/(n-1)-a.mean())**4)),'center pair p00 %.9g p11 %.9g average p00 %.9g; sd of frequency %.9g'%(a[i],b[i],a.mean(),np.sqrt(v@(c/(n-1)-a.mean())**2)),flush=True)
