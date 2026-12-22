import numpy as np
from fast_return import seq,kernel
def probe(P,I,r=.5,z=-1):
    n=len(P)
    X=seq(n)
    lam=np.broadcast_to(z,(n,)).astype(float).copy()
    lam[I]=0.
    a=.5+np.zeros(n)
    a[I]=r
    S=1-X*(1-lam)
    H=np.linalg.solve(np.eye(n)-S[:,:,None]*P,S*(1-P.sum(1)))
    K=(H@P.T+(1-P.sum(1)))*(1-X/a)
    F=np.prod(np.where(X[None,:,:],K[:,None,:],1),axis=2)
    if np.linalg.cond(F)>1.e10: raise ValueError('singular')
    pi=np.linalg.solve(F,np.eye(1,2**n)[0])
    return pi@X,pi@np.prod(X[:,I],axis=1),pi
if __name__=='__main__':
 for I in [[0],[1],[0,1],[0,2]]:
    for r in [.02,.5,.98]:
        ans=[]
        for n in range(max(2,max(I)+1),11):
            P=kernel([n])*.9999
            try:q=probe(P,I,r)
            except ValueError: ans.append(0.);continue
            ans.append(q[1])
        print('line',I,r,np.round(ans,8),flush=True)
