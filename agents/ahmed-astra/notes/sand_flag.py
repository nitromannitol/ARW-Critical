"""Test invariance of positive matrix inequalities after prescribed C insertions."""
import numpy as np
from scipy.optimize import linprog

def spec(K):
    n=len(K)
    B=np.arange(1,1<<n)[:,None]>>np.arange(n)&1
    a=np.linalg.solve(K[None,:,:]*B[:,:,None]+np.eye(n)[None,:,:]*(1-B[:,:,None]),B[:,:,None])[:,:,0]
    b=(1-a@K)*(1-B)
    wt=np.prod(np.where(np.vstack([np.zeros(n),B])[:,None,:],b[None],1.),axis=2)[:-1]
    return a,b,wt
def program(K,z,normal=True,repeats=0,signs=False):
    n=len(K)
    a,b,w=spec(K)
    if repeats>0:
       w=np.concatenate([w]+[w*b[None,:,i] for i in range(n)],axis=0)
    w=w/np.maximum(abs(w).max(axis=1,keepdims=True),1.e-12)
    M=np.einsum('si,sj,ts->tsij',a,a,w)
    eq=(a@z)[:,None]*a
    if normal:eq=np.c_[eq,np.einsum('tshh->s',M)]
    rhs=np.r_[np.zeros(n),1] if normal else np.zeros(n)
    obj=-(a@z)**2*a.sum(axis=1)
    tests=list(np.einsum('tsii->tis',M).reshape(-1,len(a)))
    if signs:tests.extend(-np.diag(np.sign(np.prod(b-a,axis=1))))
    for i in range(80):
       lp=linprog(obj, -np.asarray(tests),np.zeros(len(tests)),eq.T,rhs,bounds=[(-100,100)] if normal else [(-1,1)],method="highs")
       if not lp.success:return ('error',lp.message)
       if lp.fun>=-1.e-8:return ('ok',lp.fun)
       h=np.einsum('tsij,s->tij',M,lp.x)
       e,Q=np.linalg.eigh(h)
       if e.min()>=-1.e-7:
          return ('no',lp.fun,lp.x,z,e,h)
       t,j=np.where(e<-1.e-8)
       tests.extend(np.einsum('tsij,ti,tj->ts',M[t],Q[t,:,j],Q[t,:,j]))
    return ('?',lp.fun)
def minor(n,m,r):
    P=(np.eye(n,k=1)+np.eye(n,k=-1))
    P[0,-1]=P[-1,0]=1
    K=np.linalg.inv(np.eye(n)-r*P/2)-np.eye(n)/2
    return K[:m,:m]
