"""Compare annealed continuation on a seeded stable background to a walk through all old sites."""
from rangemap import *
def tracevis(g,r,S):
 n=g.n
 ans=np.zeros((n,n))
 a=np.arange(n)
 T=(S>>a&1)==0;U=~T
 if not T.any():return ans
 G=np.linalg.inv(np.eye(U.sum())-g.P[U,:][:,U])
 t=G@g.P[U,:][:,T]
 P=g.P[T,:][:,T]+g.P[T,:][:,U]@t
 v=g.exit[T]+g.P[T,:][:,U]@G@g.exit[U]
 h=Graph(P,g.c[T],v)
 O=(np.arange(h.N)[:,None]>>np.arange(h.n))&1
 K=Fmap(h,r)[-1]
 ans[np.ix_(T,T)]=K[2**np.arange(h.n)]@O
 ans[np.ix_(U,T)]=t@ans[np.ix_(T,T)]
 return ans
def testher(g,r):
 K=Fmap(g,r)[-1]
 O=(np.arange(g.N)[:,None]>>np.arange(g.n))&1
 Q=K@O
 v=np.stack([tracevis(g,r,m) for m in range(g.N)])
 tr=(K@v.reshape(g.N,-1)).reshape(g.N,g.n,g.n)
 ids=np.arange(g.N)
 st=ids[:,None]|2**np.arange(g.n)[None,:]
 real=Q[st]-Q[:,None,:]
 for mask,i in zip(*np.nonzero(O)):
    a=O[mask].astype(bool)
    R=np.linalg.solve(np.eye(a.sum())-g.P[a,:][:,a],g.P[a,:][:,~a])
    real[mask,i]=R[list(np.where(a)[0]).index(i)]@real[mask,~a]
 return tr-real

