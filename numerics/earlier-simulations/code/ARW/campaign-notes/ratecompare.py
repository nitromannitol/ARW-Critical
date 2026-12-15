from finite import *
from jointder import sigma
def tests(g,i=0):
 b=np.arange(g.N)[:,None]>>np.arange(g.n)&1
 N=b.sum(axis=1)
 z=sigma(g,[i])
 u=z-z.sum()*g.pi
 w=b[i] # unused
 qs=[]
 for j in range(g.n):
  v=g.q(u,j)
  x=masks(g.n,j)
  ell=N[x]+1-np.array([g.apply(c,np.r_[g.P[j],g.exit[j]])@N for c in np.eye(g.N)[x]])
  qs.append(ell@v)
 p=[]
 for j in range(g.n):
  p.append((g.apply(u,j)-u)@N)
 return np.r_[u@N,(u@b).max(),np.bincount(N,weights=u)[::-1].cumsum().max(),min(qs),min(p),max((g.apply(u,j))@N for j in range(g.n))]
if __name__=='__main__':
 for n in range(2,9):
  print('line',n,tests(line(n),n//2),flush=True)
 np.random.seed(823)
 for n in range(2,7):
  stats=[]
  for k in range(200):
   g=rand(n,np.exp(np.random.uniform(-1,1,None if k%3==0 else n)),k%2)
   stats.append(tests(g,k%n))
  a=np.array(stats)
  print(n,(a.max(0)[:3],a.min(0)[3:5],a.max(0)[5]),flush=True)

