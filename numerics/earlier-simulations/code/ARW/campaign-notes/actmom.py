from finite import *
def addmat(g):
    ar=np.zeros((g.n,g.N,g.N))
    for i in range(g.n):
       mat=g.absorb[:,i,:]
       T=np.diag(mat[:,g.n])
       for j in range(g.n):
          b=masks(g.n,j,0)
          T[b,b|1<<j]+=mat[b,j]
       ar[i]=g.D@T@g.K
    return ar
def muact(g,p):
   n=g.n; N=g.N
   mu=np.zeros((N,N))
   mu[0,0]=1.
   A=addmat(g)
   I=np.eye(g.N)
   for i in range(g.n):
      b=1<<i
      active=mu[:b]@((1-p)*I+p*A[i])
      # generators for initial sleeper
      Pij=np.r_[g.P[i],g.exit[i]]
      Q=np.tensordot(g.P[i],A,axes=(0,0))+g.exit[i]*I
      sl=mu[:b]@((1-p)*I+p*((1+g.c[i])*A[i]-g.c[i]*Q))
      mu[:b]=sl
      mu[b:2*b]=active
   return mu
def census(g,p):
 mu=muact(g,p)
 eta=np.arange(g.N)[:,None]>>np.arange(g.n)&1
 W=(p-mu@eta)@np.linalg.inv(np.eye(g.n)-g.P)
 l=[]
 for i in range(g.n):
    for j in range(i):
        ids=np.arange(g.N);ids=ids[(ids>>i&1|ids>>j&1)==0]
        b=1<<i;c=1<<j
        x=W[ids+b]+W[ids+c]-W[ids]-W[ids+b+c]
        v=x.sum(axis=1)
        l.append((v.min(),i,j,ids[v.argmin()],v[0],x.min()))
 return min(l),min(x[4] for x in l),min(x[-1] for x in l)

if __name__=="__main__":
    print(census(line(8),.5),census(line(6),.55))

