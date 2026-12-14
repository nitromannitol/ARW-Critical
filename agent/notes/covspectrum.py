from finite import *
def spectrum(g):
    m=np.arange(g.N)[:,None]>>np.arange(g.n)&1
    H=np.empty((g.N,g.n))
    for D in range(g.N):
      I=m[D]==0
      H[D]=0
      H[D,I]=np.linalg.solve(np.eye(g.n)[I,:][:,I]-g.P[I,:][:,I],g.exit[I])
    vals=H+g.c[None,:]*(H-H@g.P.T-g.exit[None,:])
    Q=np.ones((g.N,g.N))
    for i in range(g.n):
       Q[:,m[:,i]>0]*=vals[:,i,None]
    Z=np.array([i.bit_count() for i in range(g.N)])
    sig=(Q@(Z*g.pi))
    mag=np.linalg.solve(Q.T,Z)
    return sig,mag,sig*mag,H
if __name__=='__main__':
 for n in range(2,9):
    g=line(n)
    a,b,c,h=spectrum(g)
    print(n,'sign',a[1:].max(),b[1:].max(), c[1:].min(),(c[1:]<-1e-9).sum(),'ranks',np.bincount([m.bit_count() for m in range(g.N)],weights=c)[1:])
    if n<=4:print(np.c_[a,b,c])
 for n in range(2,7):
    cs=[spectrum(rand(n))[2][1:].min() for j in range(100)]
    print(n,min(cs),max(cs))

