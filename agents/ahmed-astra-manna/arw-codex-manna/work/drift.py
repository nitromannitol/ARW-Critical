"""Response of original stationary pile after cutting a single avalanche. Compare with the random-walk return on the diagonal."""
from returns import *
from fourier import spectral
from returnchains import Net
def drift(P,U,r,Q):
    p=lib.marg(pi(P,r),U);n=len(U)
    try:
        if r=='ARW':raise ValueError
        _,_,F,q,H=spectral(Q,(rule(r)[0]+1,)*n,True)
        if np.linalg.cond(F)>1e9:raise ValueError
        v=F@np.array([p[tuple(h)] for h in H])
        d=np.linalg.solve(F,v[:,None]*q).T@H
        assert abs(d.imag).max()<1.e-9
        return d.real@G(Q)
    except (ValueError,np.linalg.LinAlgError):
        N=Net(Q,rule(r))
        t=[]
        for i in range(n):
            init={}
            for z,v in p.items():
                for s,w in N.add_init(z,i).items():
                    init[s]=init.get(s,0.)+w*v
            v=N.absorb(init)[0]
            t.append(mean(p)-N.mean(v))
        return np.array(t)@G(Q)
if __name__=='__main__':
    for name,P,U,r,Q in itertools.chain(allcases(),symmetric_edge_cases(),[('one',np.zeros((1,1)),[0],'SSM',np.zeros((1,1)))]):
        d=drift(P,U,r,Q)
        print(name,r,'diagonal',d.diagonal(),'min',d.min(),flush=True)
    for n in range(2,9):
        for k in range(1,n):
            print('same end',n,k,drift(path(n),list(range(k)),'SSM',path(k))[0,0],flush=True)
