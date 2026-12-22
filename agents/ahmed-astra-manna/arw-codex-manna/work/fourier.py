"""Fast check via characters. Only use when the evaluation matrix is nonsingular.
P may be batched (batch,n,n). Uses /usr/bin/python3 -B, NumPy >=2."""
import numpy as np,itertools
from functools import lru_cache
@lru_cache(maxsize=64)
def arrays(shape):
    H=np.array(list(itertools.product(*map(range,shape))))
    eig=np.exp(2j*np.pi*H/np.array(shape)) if max(shape)>2 else (1.-2.*H)
    return H,eig
def spectral(P,shape=None,extra=False,lamb=None):
    n=P.shape[-1];I=np.eye(n);H,eig=arrays((2,)*n if shape is None else shape)
    if lamb is not None:
        eig=np.where(H,lamb[...,None,:],1.)
    q=np.linalg.solve(I-eig[...,None]*P[...,None,:,:],np.broadcast_to((1-eig)[...,None],P.shape[:-2]+(len(H),n,1)))[...,0]
    z=1-q
    F=np.prod(np.where(H,z[...,None,:],1.),axis=-1) if H.max()==1 else np.prod(z[...,None,:]**H,axis=-1)
    pi=np.linalg.inv(F)[..., :,0]
    m=pi.real@H
    if extra:return m,pi.real,F,q,H
    return m
def cov(P,shape=None,lamb=None):
    n=P.shape[-1];I=np.eye(n)
    m,pi,F,q,H=spectral(P,shape,True,lamb)
    eig=arrays((2,)*n if shape is None else shape)[1]
    if lamb is not None:eig=np.where(H,lamb[...,None,:],1.)
    G=np.linalg.inv(I-P)
    L=(H-m[...,None,:])@G
    coeff=np.linalg.solve(F.swapaxes(-1,-2),L)
    cov2=np.einsum('...ai,...sa,...sj,...sw->...ijw',L*pi[...,None],F,q,coeff,optimize=True)
    dz=np.linalg.inv(I-eig[...,None]*P[...,None,:,:])*eig[...,None,:]
    grad=[]
    z=1-q
    for i in range(n):
        h=np.maximum(H-I[i],0).astype(int)
        g=np.prod(np.where(h,z[...,None,:],1.),axis=-1) if H.max()==1 else np.prod(z[...,None,:]**h,axis=-1)
        grad.append((g*H[:,i]@pi[...,None])[...,0])
    grad=np.stack(grad,axis=-1)
    dzeta=(grad[...,None,:]@dz)[...,0,:]
    cov1=np.einsum('...si,...sj,...sw->...ijw',dzeta,q,coeff,optimize=True)
    return cov1.real,cov2.real,m,pi
if __name__=='__main__':
    P=np.array([[0,.24,.04],[.002,0,.66],[.013,.987,0]])
    for sh in [None,(3,3,3)]:
        a,b,m,pi=cov(P[None],sh)
        print(a,b,m,pi)
        Q=P.copy();Q[0,2]+=1.e-6
        print((spectral(Q,sh)-m)@np.linalg.inv(np.eye(3)-P)/1.e-6,a[0,0,2])
