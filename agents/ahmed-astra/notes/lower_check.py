"""Numerical stress checks for lower.tex using the IDLA basis. Row convention."""
from finite import *
from math import exp
def kernel(g,i):
    return np.array([g.apply(v,i) for v in np.eye(g.N)])
def M(g,i):
    mat=np.eye(g.N)
    no=masks(g.n,i)
    mat[:,no]-=np.array([g.q(v,i) for v in np.eye(g.N)])/(1+g.c[i])
    return mat
def tests(g,q):
    n=g.n
    p=np.linalg.solve(np.eye(n)-g.P,q)
    G=np.linalg.inv(np.eye(n)-g.P)
    theta=np.random.uniform(.02,.50)
    a=Graph(g.P,g.c,g.exit-q*theta)
    mats=[kernel(a,i) for i in range(n)]
    proj=[M(a,i) for i in range(n)]
    ab=np.array([mats[x].sum(axis=1) for x in range(n)])
    X=np.random.randint(n,size=np.random.randint(0,10))
    Y=np.random.randint(n,size=np.random.randint(0,15))
    mu=g.pi
    for i in X:mu=mu@mats[i]
    m=mu.copy()
    for i in Y:m=m@proj[i]
    right=mu.copy()
    for i in set(Y):right=(right@mats[i])@mats[i]
    assert right.sum()-1e-6<=m.sum()<=mu.sum()+1e-6
    gap=1-ab@mu/mu.sum()
    assert np.min(theta*p-gap)>-1e-6
    assert np.min(gap-theta*p*np.exp(-4*theta*(G@p**2)/p))>-1e-6
    bits=(np.arange(g.N)[:,None]>>np.arange(g.n))&1
    vals=g.pi@bits
    for i in range(n):
       tr=g.remove(i,'trace')
       u=fold(g.pi,i,1)
       s=1/(1+g.c[i])
       assert np.min(u-s*tr.pi)>-1e-6
       drop=np.zeros(g.N)
       drop[masks(g.n,i)]=u
       jumped=g.apply(drop,np.r_[g.P[i],g.exit[i]])
       agg=(g.pi*bits[:,i]-jumped)@bits@G
       assert np.min(agg-s*G[i]/G[i,i])>-1e-6
       assert np.min(G[i]-agg)>-1e-6
if __name__=='__main__':
 np.random.seed(712)
 for n in range(2,7):
   for z in range(50):
     g=rand(n,np.exp(np.random.uniform(-1,1,n)),z%2==0)
     tests(g,g.exit*np.random.rand(n))
   print('passed',50,'networks of size',n,flush=True)

