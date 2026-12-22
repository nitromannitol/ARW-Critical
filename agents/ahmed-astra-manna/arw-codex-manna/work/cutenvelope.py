"""Outgoing cut with deterministic upper bounds for the number of redirects."""
from returns import *
def test(name,P,U,r,Q):
    R=np.zeros_like(P)
    R[np.ix_(U,U)]=Q
    W=sorted(set(range(len(P)))-set(U))
    R[np.ix_(W,W)]=restrict(P,W)
    add=P-R
    m=mean(pi(P,r)); p=pi(R,r); g=G(P);h=G(R)
    deliveries=(m@g)@add+(g.T*add).sum(0)
    q=pi(P,r);err=[]
    for i in range(len(P)):
        # optimally round down a continuous balance for each coordinate
        # cost E D/(1+n) + n G
        val=0.
        for j,D in enumerate(deliveries):
            if h[j,i]<1.e-14:continue
            n=max(0,int(np.sqrt(D/h[j,i])))
            val+=min(D/(1.+k)+k*h[j,i] for k in [max(0,n-1),n])
        y=lib.marg(q,[i]);z=lib.marg(p,[i])
        tv=.5*sum(abs(y.get(x,0.)-z.get(x,0.)) for x in set(y)|set(z))
        err.append(tv-val)
    print(name,r,'largest TV minus bound',max(err),flush=True)
    assert max(err)<1.e-9
if __name__=='__main__':
    for row in itertools.chain(allcases(),symmetric_edge_cases()):test(*row)
    test('one',np.array([[.5]]),[0],'SSM',np.zeros((1,1)))
    for d in [1,2,3,4,8,16]:
        P=path(8)/d
        test('thin 8 d=%d'%d,P,list(range(7)),'SSM',P[:7,:7])
