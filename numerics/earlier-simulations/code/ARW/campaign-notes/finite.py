import numpy as np
from functools import cached_property
import itertools as it
def masks(n,i,b=0):
 a=np.arange(1<<n)
 return a[a>>i&1==b]
def fold(a,i,b,axis=0):
 return np.take(a,masks(a.shape[axis].bit_length()-1,i,b),axis=axis)
def sub(A,i):
 return np.delete(np.delete(A,i,axis=0),i,axis=1)
class Graph:
 # uses ROW measures.
 def __init__(self,P,c=1.,exit=None):
    self.P=np.asarray(P)*1.
    self.n=len(self.P)
    self.c=np.full(self.n,c)*1.
    self.exit=np.asarray(exit) if exit is not None else 1.-self.P.sum(axis=1)
    self.N=1<<self.n
 def remove(self,i,kind="trace"):
   p=sub(self.P,i);exit=np.delete(self.exit,i)
   col=np.delete(self.P[:,i],i)
   if kind=="trace":
      col=col/(1-self.P[i,i])
      p+=np.outer(col,np.delete(self.P[i,:],i))
      exit+=col*self.exit[i]
   elif kind=="kill":exit+=col
   return Graph(p,np.delete(self.c,i),exit)
 @cached_property
 def absorb(self):
    R=np.zeros((self.N,self.n,self.n+1))
    for m in range(self.N):
      o=np.where((m>>np.arange(self.n))&1)[0]
      k=np.where(((m>>np.arange(self.n))&1)==0)[0]
      R[m,k,k]=1
      W=np.column_stack([self.P[o][:,k],self.exit[o]])
      R[m][np.ix_(o,np.r_[k,self.n])]=np.linalg.solve(np.eye(len(o))-self.P[o][:,o],W)
    return R
 @cached_property
 def D(self):
    D=np.zeros((self.N,self.N));D[0,0]=1
    coef=np.column_stack((np.eye(self.n)*(1+self.c[:,None])-self.c[:,None]*self.P,-self.c*self.exit))
    for m in range(1,self.N):
       x=(m&-m).bit_length()-1;last=m^(1<<x)
       vals=D[last,:,None]*(coef[x,:-1]@self.absorb)
       vals[:,-1]+=D[last]*coef[x,-1]
       D[m]=self.to_rows(vals)
    return D
 def to_rows(self,values):
    a=values[:,-1].copy()
    for i in range(self.n):
      b=masks(self.n,i,0)
      a[b|1<<i]+=values[b,i]
    return a
 @cached_property
 def K(self):return np.linalg.inv(self.D)
 @cached_property
 def pi(self):return self.K[-1]
 def add(self,m,i):
    if isinstance(i,int):
        return self.to_rows(m[:,None]*self.absorb[:,i])@self.K # m in active basis
    return self.to_rows(m[:,None]*(i[:self.n]@self.absorb))@self.K+i[self.n]*(m@self.K)
 def apply(self,v,i):
    return self.add(v@self.D,i)
 def q(self,v,i):
    no=masks(self.n,i)
    return (v@self.D)[no]@np.linalg.inv(self.D[no,:][:,no])
 def qs(self,v):
    return np.concatenate([self.q(v,i) for i in range(self.n)])
def line(n,c=1):
    return Graph((np.eye(n,k=1)+np.eye(n,k=-1))*.5,c)
def rand(n,c=1,sym=False):
    P=np.random.exponential(size=(n+1,n+1))**2
    if sym:P+=P.T
    np.fill_diagonal(P,0)
    return Graph((P/P.sum(axis=1,keepdims=True))[:n,:n],c)
def test(G,i):
    T=G.remove(i);p=fold(G.pi,i,1);q=fold(G.pi,i,0)
    B=np.r_[np.delete(G.P[i],i),G.exit[i]]/(1-G.P[i,i])
    assert abs(T.pi-(q+T.apply(p,B))).max()<1e-6
    return T.qs(p),T.qs(q),T.qs(p+q)
def tests(G):
    v,w,t=[np.concatenate(x) for x in zip(*(test(G,i) for i in range(G.n)))]
    return np.r_[v.min(),w.max(),t.min(),t.max()]
if __name__=='__main__':
 for n in range(2,9):print('line',n,tests(line(n)))
 for n in range(2,7):
    X=np.array([tests(rand(n)) for _ in range(50)])
    print(n,X.min(0),X.max(0))

