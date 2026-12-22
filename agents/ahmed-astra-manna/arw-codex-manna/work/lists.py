"""Exact finite-state tests up to floating point. Test support sets of the completed
walks together with the loop soup, by solving for every avoidance event. Also test
the single-site counts at thresholds 1 through 20 and the common-exit marginals."""
from returns import *
def avoid(P,m,S,extra):
    if len(S)==0:return 1.
    V=sorted(set(range(len(P)))-set(S))
    det=np.linalg.det(np.eye(len(P))-P)
    Q=restrict(P,V)
    h=np.zeros(len(P))
    h[V]=G(Q)@(1-P.sum(1))[V]
    H=np.array(list(m))
    v=np.sum(np.prod(h**(H+extra),axis=1)*np.array(list(m.values())))
    return v*det/np.linalg.det(np.eye(len(V))-Q)
def occupied(P,m,extra):
    n=len(P);M=1<<n
    x=np.array([avoid(P,m,[i for i in range(n) if (1<<i)&k==0],extra) for k in range(M)])
    for j in range(n):
        for k in range(M):
            if k&(1<<j):x[k]-=x[k^(1<<j)]
    assert x.min()>-1.e-11
    return {tuple((k>>i)&1 for i in range(n)):w for k,w in enumerate(x) if w>1.e-14}
def tails(P,m,i,extra):
    g=G(P);r=g[i,i]
    z=marks(m,np.clip(g[:,i]/r,0,1))
    for j,v in enumerate(extra):
        for _ in range(v):
            if g[j,i]>0:z=np.convolve(z,[1-g[j,i]/r,g[j,i]/r])
    # conditional on l hits, total at i is sum of l geometric(1/r) on 1.. and
    # an independent geometric(1/r) on 0..
    p=1/r;t=np.arange(20)
    u=np.zeros(20)
    for j,w in enumerate(z):
        u+=w*math.comb(t,j)*p**(j+1)*(max(0.,1-p))**np.maximum(t-j,0)
    return 1-u.cumsum()
def check(T,P,U,r,Q,a=None,b=None):
    m=pi(Q,r);n=pi(P,r)
    if a is None:a=np.zeros(len(Q),dtype=int)
    if b is None:b=np.zeros(len(P),dtype=int)
    v=occupied(Q,m,a);w=lib.marg(occupied(P,n,b),U)
    deficit=lib.dominated(v,w)
    t=np.array([tails(P,n,x,b)-tails(Q,m,i,a) for i,x in enumerate(U)])
    g0,g1=G(Q),G(P)
    gains=((mean(n)+b)@g1+g1.diagonal()-1)[U]-((mean(m)+a)@g0+g0.diagonal()-1)
    print(T,r,'deficit %.5g min first %.9g min tails %.5g min mean %.9g'%(deficit,t[:,0].min(),t.min(),gains.min()),flush=True)
    assert deficit<1.e-10 and t.min()>-1.e-10 and gains.min()>-1.e-10
if __name__=='__main__':
    for ex in itertools.chain(allcases(),symmetric_edge_cases()):check(*ex)
    P=np.zeros((1,1));check('one',P,[0],'SSM',P,np.array([1]),np.array([2]))
    a=1/8
    T=np.array([[0,a,0,0],[1-a,0,a,0],[0,1-a,0,0],[0,0,0,0]])
    P=T.copy();P[0,3]=1-a;P[2,0]=a
    check('two destinations',P,[0,1,2,3],'SSM',T)
