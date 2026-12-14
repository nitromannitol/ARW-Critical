"""Test stability of the homogeneous Poisson Hessian on symmetric networks."""
import numpy as np
from scipy.optimize import differential_evolution
from sand_curvature import Curvature
def network(q,n):
    P=np.zeros((n,n))
    P[np.tril_indices(n,-1)]=np.exp(q[:-2])
    P+=P.T
    v=P.sum(axis=1)
    P=P/np.maximum(v[:,None],v[None,:])
    return P*(1-np.exp(q[-2]))
def test(q,n,kind,extended=False):
    P=network(q,n)
    p=q[-1]
    try:
        M=Curvature(P)
        if M.err>2e-11:return .3
        g,l,r,H,v=M.response([p])
        g=g[0].T
        H=H[0]
        d=H.diagonal(axis1=-2,axis2=-1)
        if np.min(g)<-1e-7:return .3
        if kind==0:
            sq=np.sqrt(d.clip(min=1e-9))
            score=np.linalg.eigvalsh(H/(sq[:,:,None]*sq[:,None,:]))[:,0]
        elif kind==1:
            score=(d/g.clip(min=1.e-7)).min(axis=-1)
        elif kind==2:
            score=((d[:,:,None]+d[:,None,:]-2*H)/(d[:,:,None]+d[:,None,:]).clip(min=1.e-8)+np.eye(n)).min(axis=(1,2))
        elif kind==3:
            score=H.min(axis=(1,2))
        elif kind==4:
            score=(np.linalg.eigvalsh(H)[:,0]+.01)/d.max(axis=1)
        else:raise ValueError
        if extended:
            return (score,P,p,H[np.argmin(score)],g[np.argmin(score)])
        return np.min(score)
    except np.linalg.LinAlgError:return .3
if __name__=='__main__':
    import sys
    a,n,kind,N=map(int,sys.argv[1:])
    for j in range(5):
        args=(n,kind)
        vals=[(-6,3)]*(n*(n-1)//2)+[(-4,-.1),(.07,.95)]
        res=differential_evolution(test,vals,args=args,maxiter=N,seed=j+a,popsize=7,tol=1.e-7,polish=False)
        print(j,n,kind,res.fun,res.x,flush=True)
        if res.fun<-.0001:
            print(test(res.x,*args,extended=True),flush=True)
            break
