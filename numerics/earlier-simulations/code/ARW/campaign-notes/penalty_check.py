"""Finite matrix diagnostics for the reward penalty in results/lower.tex."""
from finite import Graph, masks, rand, np
from lower_check import kernel

def tests(g):
    n = g.n
    G = np.linalg.inv(np.eye(n)-g.P)
    E = np.column_stack([g.P,g.exit])
    w,v = np.random.uniform(size=(2,n,n+1))**2
    p,q = [G@(E*cost).sum(1) for cost in (w,v)]
    bits = (np.arange(g.N)[:,None]>>np.arange(n))&1
    obs = bits@q
    R = np.stack([q[j]+obs-kernel(g,j)@obs for j in range(n)])
    assert np.min(R)>-1e-7
    assert np.max(np.abs(R@g.pi-q))<1e-7
    def penalty(t):
        Y = E*np.exp(-t*w)
        return Graph(Y[:,:n],g.c,Y[:,n])
    delta = 1e-6/max(1,p.max())
    nu = (penalty(-delta).pi-penalty(delta).pi)/(2*delta)
    assert np.min(g.qs(nu)) > -1e-5
    t = np.exp(np.random.uniform(-4,1))
    a = penalty(t)
    mu = g.pi
    for i in np.random.randint(n,size=np.random.randint(1,8)):
        mu = a.apply(mu,int(i))
    assert np.min(g.pi-mu)>-1e-7
    assert np.min(a.qs(mu))>-1e-7
    assert np.min(g.qs(mu)+t*g.qs(nu))>-1e-5
    D = q*mu.sum()-R@mu
    errors = t*(g.c/(1+g.c))*p*q
    assert np.min((np.eye(n)-g.P)@D+errors)>-1e-7
    for b in range(1,1<<n):
        X = np.where((b>>np.arange(n))&1)[0]
        Y = np.where((b>>np.arange(n))&1==0)[0]
        cost = errors[X]+g.P[np.ix_(X,Y)]@q[Y]
        assert np.min(D[X]+np.linalg.solve(np.eye(len(X))-g.P[np.ix_(X,X)],cost))>-1e-7
if __name__=='__main__':
    np.random.seed(416)
    for n in range(2,7):
        for i in range(50):
            tests(rand(n,np.exp(np.random.uniform(-1,1,n)),i%2==0))
        print('passed 50 networks of size',n,flush=True)
