"""Check the balanced suffix identity for two letters, and the local bound on all cuts."""
from check import *
from letters import flip
def balanced():
    # Type does not affect the state transition, the number emitted or routing law.
    # Collapse the two types. A one-letter Q avalanche generating function is
    # F = sum_{q,c} B[q,c] z^c F^q, q returns and c cut marks.
    q=.05; p=.165
    def pi(r):
        a,b=flip(0,r,96),flip(1,r,96)
        return np.array([b,a])/(a+b)
    N=54
    F=np.zeros((N+1,2,2))
    for _ in range(62):
        A=q*F
        A[0]+=(1-p)*np.eye(2);A[1]+=(p-q)*np.eye(2)
        F[:,0,:]=A[:,1,:]
        F[:,1,:]=0.
        for i in range(N+1):
            F[i:,1,:]+=A[i,0,:]@A[:N+1-i]
    T=np.zeros_like(F);T[0]=np.eye(2)
    out=np.zeros((4,2))
    for n in range(N+1):
        for v in range(min(n+1,4)):out[v]+=pi(p)@T[n-v]
        T=np.array([sum(F[k]@T[i-k] for k in range(i+1)) for i in range(N+1)])
    exp=pi(q)*(1-1.5*q)/(1-1.5*p)
    print('matrix occupation identity',out,'expected',exp,'maximum error',abs(out-exp).max())
    assert abs(out-exp).max()<1.e-12
def distribution(p,A):
    ans={}
    for z,w in p.items():
        t=tuple(z[i] for i in A);ans[t]=ans.get(t,0)+w
    return ans
def check_bound(name,R,U,r,Q):
    # Domain -> cut arrivals into the extra vertex. Ordered edges -> move one row.
    n=len(R)
    if Q is None:
        x=next(i for i in range(n) if i not in U)
        q=R.copy();q[:,x]=0.
        pairs=[(q,R,R[:,x],np.eye(n)[x])]
    else:
        pairs=[(q,v,c,(v-q).sum(0)/c.sum()) for q,v,c in streams(R,U,Q)]
    margin=np.inf; tv=0.
    for q,v,c,b in pairs:
        h=G(q)@c; g=b@G(q);p=b@h
        x=law(q,r);y=law(v,r)
        assert np.allclose(v,q+np.outer(c,b))
        B=r-1 if isinstance(r,int) else 1
        for A in [[i] for i in U]+[U]:
            a=distribution(x,A);d=distribution(y,A)
            delta=.5*sum(abs(a.get(z,0)-d.get(z,0)) for z in set(a)|set(d))
            tv=max(tv,delta)
            for T in [[],U,list(range(n))]+[[i] for i in range(n)]:
                f=np.zeros(n)
                if T:f[T]=G(q[np.ix_(T,T)])@c[T]
                assert min(c+q@f-f)>-1.e-12
                m=2.**np.arange(44)
                bound=(p-b@f+B*f.sum()/m+(p-(b@f)**2)*8*(1+np.log2(m))/((1-p)*m)+m*g[A].sum())/(1-p)
                margin=min(margin,bound.min()-delta)
    print('%-12s tv %.6g  min raw bound minus tv %.7g'%(name,tv,margin))
    assert margin>=-1.e-10
if __name__=='__main__':
    balanced()
    for t in cases():check_bound(*t)
    check_bound('input site',np.zeros((1,1)),[],2,None)
