from finite import *
from scipy.optimize import linprog
def candidates(g):
   n=g.n; result=[]
   for i in range(n):
       b=np.arange(n)!=i
       u=Graph(g.P[b][:,b],g.c[b],g.exit[b])
       cols=np.zeros((g.N,u.N))
       cols[masks(n,i)]=np.eye(u.N)
       cols[masks(n,i,1)]=-g.c[i]*np.array([u.add(d,np.r_[g.P[i,b],g.exit[i]]) for d in u.D])
       Q=np.zeros((u.N,u.N));Q[0]=1
       A=[np.array([u.add(d,j) for d in u.D]) for j in range(n-1)]
       for m in range(1,u.N):
          k=(m&-m).bit_length()-1
          Q[m]=A[k]@Q[m^1<<k]
       result.append(-cols@Q.T)
   return np.concatenate(result,axis=1)
def trial(g):
   C=candidates(g)
   x=np.arange(g.N)[:,None]>>np.arange(g.n)&1
   X=np.column_stack([x,x.sum(axis=1)])
   assert abs(g.pi@C).max()<1e-6
   return [linprog(np.ones(C.shape[1]),A_eq=C[:-1],b_eq=(z-g.pi@z)[:-1],method='highs').status for z in X.T]

