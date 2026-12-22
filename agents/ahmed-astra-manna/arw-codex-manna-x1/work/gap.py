from test import *
from trace import trace
def chk(p,k,W):
    S=sorted(set(range(len(p)))-set(W))
    z=mn(law(p,k))
    r=np.zeros(len(p)); r[S]=mn(law(trace(p,S),k))
    u=z-r
    u[W]-=((k or 2)-1)/2
    return u.sum(),u@G(p)
if __name__=='__main__':
    for name,p,U,k,t in tests():
        if t is not None:U=U[:-1]
        print(name,chk(p,k,sorted(set(range(len(p)))-set(U))))
    rng=np.random.default_rng(3)
    for s in range(1500):
        n=3
        p=rng.dirichlet(np.ones(n+1)*.4,n)[:,:n]
        d,v=chk(p,2,[2])
        if d<-1e-8:
            print('negative',p,d,v);break
