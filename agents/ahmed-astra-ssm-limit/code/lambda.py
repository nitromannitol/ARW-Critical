import itertools,numpy as np
from cov import kernel
def mass(P,z,X):
    t=(1-z)/2
    n=len(P)
    s=1-(1-z)*X
    H=np.linalg.solve(np.eye(n)-s[:,:,None]*P,s*(1-P.sum(1)))
    K=(H@P.T+(1-P.sum(1)))*(1-2*X)
    F=np.prod(np.where(X[None,:,:],K[:,None,:],1),axis=2)
    pi=np.linalg.solve(F,np.eye(1,2**n)[0])
    return pi
def coeff(P):
    X=np.array(list(itertools.product([0,1],repeat=len(P))))
    N=60;r=.72
    pol=np.array([mass(P,z,X) for z in r*np.exp(2j*np.pi*np.arange(N)/N)])
    c=np.fft.fft(pol,axis=0).real/N/r**np.arange(N)[:,None]
    return X,c[:15]
if __name__=='__main__':
    for box in [[2],[3],[4],[5],[6],[7],[2,2],[2,3]]:
        X,c=coeff(kernel(box))
        print(box,flush=True)
        for obs in [1-X[:,0],1-X[:,len(X[0])//2],np.prod(1-X[:,0:2],1),np.prod(X[:,0:2],1)]:print(np.round(c@obs,7))
