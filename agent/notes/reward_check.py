"""Finite-matrix checks of results/rewards.tex using notes/finite.py row convention."""
from finite import *
from lower_check import kernel, M

def test(G):
    n = G.n
    bits = (np.arange(1<<n)[:,None]>>np.arange(n))&1
    i = np.random.randint(n)
    j = np.random.choice(np.r_[np.arange(i),np.arange(i+1,n+1)])
    step = 1e-5
    def shifted(z, redir=False):
        P = G.P.copy()
        exit = G.exit.copy()
        if redir:
            P[i,j] += z-1.
            exit[i] -= z-1.
        elif j==n:
            exit[i] *= z
        else:
            P[i,j] *= z
        return Graph(P,G.c,exit)
    plus = shifted(1+step)
    minus = shifted(1-step)
    nu = (plus.pi-minus.pi)/(2*step)
    assert G.qs(nu).min()>-1e-6
    if j<n:
        a = (shifted(1+step,True).pi-shifted(1-step,True).pi)/(2*step)
        # Redirection of a sink, so use the sink column in place of the internal one.
        basis = np.eye(n)[i]
        # Differentiate in absolute sink mass to avoid dividing a sampled
        # difference by a tiny edge probability. The algebra extends locally
        # to signed coefficients even at a zero sink edge.
        sinknu=(Graph(G.P,G.c,G.exit+step*basis).pi-Graph(G.P,G.c,G.exit-step*basis).pi)/(2*step)
        assert abs(G.apply(sinknu,int(j))-sinknu-a).max()<3e-6
    mu = nu.copy()
    pp = G.pi.copy()
    mm = G.pi.copy()
    for x in np.random.permutation(n):
        b = G.apply(mu,int(x))
        assert ((b-mu)@bits).min()>-1e-6
        mu = b
        pp = plus.apply(pp,int(x))
        mm = minus.apply(mm,int(x))
        r=(pp-mm)/(2*step)
        assert abs(mu-nu+r-r.sum()*G.pi).max()<1e-6
    assert abs(mu-G.pi*nu.sum()).max()<1e-6
    # Mark all sink edges, sum over the exit path including repeated sites by iteration.
    z = np.random.uniform(.1,.9)
    A = Graph(G.P,G.c,G.exit*z)
    q = np.array([M(A,k) for k in range(n)])
    B = np.array([kernel(A,k) for k in range(n)])
    rhs = 1.-B.sum(axis=2)
    expect = (1.-z)*G.exit[:,None] + G.P@rhs
    out = (q@expect[:,:,None])[:,:,0]
    assert np.max(abs(out-rhs))<1e-6

if __name__=='__main__':
    np.random.seed(344)
    for n in range(2,7):
        for t in range(30):
            test(rand(n,np.exp(np.random.uniform(-1,1,n)),t%2==0))
        print('passed',30,'networks of size',n,flush=True)

