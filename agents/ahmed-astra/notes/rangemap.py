"""Compute the triangular transform from ARW visit probabilities to occupation changes."""
from spine import *

def Fmap(g,r):
 n=g.n; N=2**n
 ind=np.arange(N)[:,None]>>np.arange(n)&1
 full=ind.sum(axis=1)
 m=np.prod(np.where(ind!=0,r,1-r),axis=1)
 Y=np.empty((N,n))
 Q=np.zeros((N,N))
 Q[0,0]=1
 for t in range(1,N):
    il=np.where(ind[t])[0]
    h=Graph(g.P[il,:][:,il],g.c[il],g.exit[il])
    A=addmat(h)
    H=np.zeros_like(h.D)
    H[0]=init(h,r)
    for i in range(h.n):H[2**i:2**(i+1)]=H[:2**i]@A[i]
    Q[np.arange(N)&t==np.arange(N),t]=H.sum(axis=1)
    if t==N-1:Y=H@ind-r
 C=(np.arange(N)[:,None]&np.arange(N))==np.arange(N)[:,None]
 K=Q@np.linalg.inv(C)
 F=np.linalg.solve(K,Y)
 return F,np.linalg.solve(C.T,F),K

