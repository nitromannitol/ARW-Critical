import numpy as np
from finite import *
def spectrum(g):
    n=g.n;H=np.linalg.inv(np.eye(n)-g.P)
    bits=np.arange(g.N)[:,None]>>np.arange(n)&1
    a=np.zeros((g.N,n))
    for i,mask in enumerate(bits):
      I=np.where(mask)[0]
      if len(I):a[i,I]=np.linalg.solve(H[np.ix_(I,I)],np.ones(len(I)))
    q=a@H.T
    w=q+a*g.c
    D=np.ones((g.N,g.N))
    rhs=np.zeros((g.N,g.n))
    for i in range(g.n):
        D[1<<i:2<<i]=D[:1<<i]*w[:,i]
        rhs[1<<i]=H[i]
    c=np.linalg.solve(D,rhs)
    return q,a,w,c,bits
def cut(g):
    q,a,w,c,b=spectrum(g)
    meet=(b@b.T==b.sum(axis=1)[None,:]).astype(float)
    Z=np.einsum("si,sj,s->sij",a,c,g.c[0]*np.ones(len(c)))
    mu=np.einsum("st,tij->sij",meet,Z)
    return mu
def cycle(n,r=.98,t=1.):
    P=np.eye(n,k=1)+np.eye(n,k=-n+1)
    return Graph(r*(P+P.T)/2,t)

def gradients(g,r):
    q,a,w,c,b=spectrum(g)
    C=np.prod(np.where(b[None,:,:],-a[:,None,:],(1-r*w[:,None,:])),axis=2)
    f=-C.T@c
    return f,b
def gtest(g,r):
    f,b=gradients(g,r)
    k=np.where(b.sum(axis=1)==2)[0]
    u=np.unravel_index(f[k].argmin(),(len(k),g.n))
    return f[k].min(), f[k].sum(axis=1).min(),k[u[0]],u[1],f[1:].min()
