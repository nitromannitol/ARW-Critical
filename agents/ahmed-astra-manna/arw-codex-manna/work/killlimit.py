"""Test the Green-sum bound on changes of joint heights, including dissipation."""
from returns import *
def check(T,P,U,r,Q):
    p=pi(P,r);q=pi(Q,r)
    a=lib.marg(p,U)
    A=np.zeros_like(P)
    A[np.ix_(U,U)]=Q
    V=sorted(set(range(len(P)))-set(U))
    if V:A[np.ix_(V,V)]=restrict(P,V)
    g=G(P);h=G(A)
    errs=[]
    # TV bounded by mean gain of lengths + mean gain of arrivals.
    L=mean(p)@g+np.diag(g)-1
    L0=mean(pi(A,r))@h+np.diag(h)-1
    for S in ([i] for i in range(len(U)+1)):
        if S[0]==len(U):S=list(range(len(U)))
        Y=[U[i] for i in S]
        b,c=lib.marg(a,S),lib.marg(q,S)
        tv=.5*sum(abs(b.get(x,0)-c.get(x,0)) for x in set(b)|set(c))
        gain=(2*(L-L0)-mean(p)+mean(pi(A,r)))[Y].sum()
        errs.append(tv-gain)
    print(T,r,'worst surplus TV',max(errs),flush=True)
    assert max(errs)<1.e-9
if __name__=='__main__':
    for row in itertools.chain(allcases(),symmetric_edge_cases()):check(*row)
    check('one',np.array([[.42]]),[0],'SSM',np.zeros((1,1)))
    for n in range(1,10):
        p=path(n)
        print('path',n,'mean densities for killing 1/4,1/32,1/256,0',*[mean(pi((1-t)*p)).mean() for t in [.25,.03125,1./256,0.]],flush=True)
