from finite import *
def fullspec(g):
  m=np.arange(g.N)[:,None]>>np.arange(g.n)&1
  H=np.zeros((g.N,g.n))
  for D in range(g.N):
      I=m[D]==0
      H[D,I]=np.linalg.solve(np.eye(g.n)[I,:][:,I]-g.P[I,:][:,I],g.exit[I])
  r=H+g.c[None,:]*(H-H@g.P.T-g.exit[None,:])
  r=np.where(m==1,-g.c[None,:]*(H@g.P.T+g.exit),H)
  Q=np.ones((g.N,g.N))
  for i in range(g.n):
       Q[:,m[:,i]==0]/=r[:,i,None]
  return np.linalg.inv(Q.T)@np.array([[float(i&j==j) for j in range(g.N)] for i in range(g.N)]),H,Q
def single(g):
 n=g.n
 Mask=np.arange(g.N)[:,None]>>np.arange(n)&1
 A=np.eye(n)-g.P[None,:,:]*(1-Mask[:,None,:])
 D=np.linalg.det(A)
 L=np.linalg.inv(A)
 Z=L*g.exit
 H=Z.sum(axis=2)*(1-Mask)
 w=np.prod(g.c**Mask,axis=1)/D
 w=w/w.sum()
 M=((np.eye(n)[None]+(1-Mask[:,:,None])*0) if False else
      np.einsum("bji,bj,bi->ij",L,1-Mask,w[:,None]*(1-Mask)/np.diagonal(L,axis1=1,axis2=2)))
 d=np.linalg.inv(M@(np.eye(n)-g.P).T)
 q=(1-H)@(np.eye(n)-g.P).T
 F=1+(w@q-q)@d
 rmin=F.min()
 mx=-np.inf
 for i in range(n):
    Z=masks(n,i);a=H[Z,i];p=w[Z]/(w[Z+(1<<i)]+w[Z])
    r=F[Z+(1<<i),i]-F[1<<i,i]-p*(1-a)/a*(F[Z,i]-F[Z+(1<<i),i])
    mx=max(mx,r.max())
 return rmin, mx,d,F

