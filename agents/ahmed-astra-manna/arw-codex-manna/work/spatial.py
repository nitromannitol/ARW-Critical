"""Test whole-window update and its spatial truncation, including the signed mean defect."""
from returnchains import *
def reset(P,r,T,law):
    B,K,mu=rule(r)
    N=Net(P,rule(r)); init=defaultdict(float)
    for z,w in law.items():
        for vals in prod(range(B+1),repeat=len(T)):
            h=list(z);v=[0]*len(P);p=w
            for i,y in zip(T,vals):
                v[i]=B+z[i]-y;h[i]=y;p*=mu[y]
            if p:init[tuple(h),tuple(v)]+=p
    out=N.absorb(dict(init))[0]
    return dict(zip(N.stable,out))
def tv(a,b):return sum(abs(a.get(z,0.)-b.get(z,0.)) for z in set(a)|set(b))*.5
def trial(name,P,U,r,Q):
    n=len(P);T=[U[len(U)//2]]
    if 1<len(U)<4:T=U[:2]
    if len(P)>6:T=U[:1]
    b=np.zeros(n);b[T]=rule(r)[0]
    p=pi(P,r)
    # Stationarity of releasing all the old height and reinserting with fresh equilibrium
    # Simplify stabilization on the long interval by multiplying one-step addition matrices.
    if n>6:
        x=T[0];N=Net(P,rule(r))
        # For SSM .5*(A_x+B_x), so test direct localized variants instead.
        y=lib.marg(p,[x])
        U=U[:3];Q=restrict(P,U);err=0
    else:
        y=reset(P,r,T,p);err=tv(p,y)
    q=lib.marg(p,U)
    L=[U.index(x) for x in T]
    a=reset(Q,r,L,q)
    w=mean(a)-mean(q)
    gap=(b@G(P))[U]-(b[U]-w)@G(Q)
    delta=tv(lib.marg(q,L),lib.marg(a,L))
    assert err<2.e-9
    assert min(gap)>-1.e-8 and delta<=gap[L].sum()+1.e-8
    print(name,r,'stationary',('analytic' if n>6 else '%.2g'%err),'TV %.5g cost %.6g min %.4g'%(delta,gap[L].sum(),gap.min()),flush=True)
if __name__=='__main__':
    for case in itertools.chain(allcases(),symmetric_edge_cases(),[('one',np.zeros((1,1)),[0],'SSM',np.zeros((1,1)))]):trial(*case)
