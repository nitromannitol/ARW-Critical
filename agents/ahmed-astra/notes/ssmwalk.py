"""Paired topplings on small signed networks. Row convention."""
import numpy as np
from scipy.linalg import expm
from functools import cached_property
class Sand:
 def __init__(self,P,exit=None):
    self.P=np.array(P,dtype=float)
    self.n=n=len(P)
    self.N=2**n
    self.e=np.array(exit) if exit is not None else 1-self.P.sum(axis=1)
    self.I=np.eye(self.N)
    self.ids=np.arange(self.N)
 @cached_property
 def A(self):
    basis=self.ids[:,None] >> np.arange(self.n) & 1
    A=np.zeros((self.n,self.N,self.N))
    for j in range(self.n):
      empty=self.ids[basis[:,j]==0]
      A[j,empty,empty|1<<j]=1.
    if not self.n:return A
    for k in range(10000):
      B=self.P @ A.reshape(self.n,-1)+self.e[:,None]*self.I.reshape(-1)
      B=B.reshape(A.shape)
      C=B @ B
      err=0
      for j in range(self.n):
        empty=self.ids[basis[:,j]==0]
        err=max(err,np.max(abs(A[j,empty|1<<j]-C[j,empty])))
        A[j,empty|1<<j]=C[j,empty]
      if err<1e-14:return A
    raise ValueError(err)
 @cached_property
 def Q(self):
    ans=np.zeros_like(self.A)
    for i in range(self.n):
       ids=np.delete(np.arange(self.n),i)
       H=Sand(self.P[np.ix_(ids,ids)]-np.outer(self.P[ids,i],self.P[i,ids]),self.e[ids]-self.P[ids,i]*self.e[i])
       C=-(self.P[i,ids] @ H.A.reshape(H.n,H.N**2)).reshape(H.I.shape)-self.e[i]*H.I
       em=self.ids[self.ids>>i&1==0]
       ans[i][np.ix_(em,em)]=H.I
       ans[i][np.ix_(em|1<<i,em)]=C
    return ans
 def poiss(self,p):
    return expm(np.sum(np.broadcast_to(p,(self.n,))[:,None,None]*(self.A-self.I),axis=0))[0]

def sline(n,w=.5):return Sand(w*(np.eye(n,k=1)+np.eye(n,k=-1)))
if __name__=='__main__':
 for n in [2,3,4,5,6]:
  S=sline(n)
  for p in [.1,.5,.7,.9,1,2,5]:
    pi=S.poiss(p)
    q=pi@S.Q
    M=S.I-S.Q
    v1=pi@M
    q2=v1@S.Q
    v2=v1@M
    print(n,p,*(f'{v.min():.3g}' for v in (q,v1,q2,v2,q.sum(axis=-1),q2.sum(axis=-1))))

