"""Poisson density response by evaluation of the quadratic sandpile relations.
For small symmetric, substochastic P with no closed class, zero diagonal.
Singular interpolation nodes (and badly conditioned samples) are skipped.
"""
import numpy as np
class Curvature:
 def __init__(self,P):
    self.P=P
    self.n=n=len(P)
    A=np.eye(n)-P
    self.G=G=np.linalg.inv(A)
    B=(np.arange(1<<n)[:,None]>>np.arange(n))&1
    q=np.linalg.solve(A+2*P[None,:,:]*B[:,:,None],2*B[:,:,None])[:,:,0]
    W=np.ones((1,1<<n))
    for col in q.T:
        W=np.concatenate((W,W*(1-col)),axis=0)
    x=np.linalg.solve(W,B)
    self.Q=q
    self.err=np.linalg.norm(W@x-B)/len(W)
    self.coef=-x@G
 def response(self,ps):
    P=self.P
    q=self.Q
    r=np.array(ps)[:,None]*np.sum(q,axis=1)
    w=np.exp(-r)[:,:,None]*self.coef[None,:,:]
    g=self.G-q.T@w
    k=np.eye(len(P))-P
    H=np.einsum("qia,ij,ik->qajk",w,q,q,optimize=True)
    vk=2*g+H.diagonal(axis1=-2,axis2=-1).transpose(0,2,1)
    return g,np.eye(len(P))-k@g,np.eye(len(P))-g@k,H,vk
def measure(P,ps):
    model=Curvature(P)
    if model.err>1.e-10:return None
    g,L,R,H,v=model.response(ps)
    di=H.diagonal(axis1=-2,axis2=-1)
    sign,logdet=np.linalg.slogdet(H)
    res=np.array([L.min(),R.min(),H.min(),np.linalg.eigvalsh(H).min(),di.min(),(di/np.maximum(1e-6,g.transpose(0,2,1))).min(),(v.transpose(0,2,1)[:,:,None,:]-H).min()])
    return res
def random_net(n,rng,bip=False):
    x=rng.exponential(size=(n,n))**rng.uniform(.4,3)
    x=np.tril(x,-1)
    if bip:
        x[:n//2]=0
        x[:,n//2:]=0
    x=x+x.T
    P=x/np.maximum(x.sum(axis=1)[:,None],x.sum(axis=1)[None,:])
    P*=1-rng.random()**4*.8
    return P
if __name__=="__main__":
 import sys
 seed=int(sys.argv[1]); n=int(sys.argv[2]); N=int(sys.argv[3])
 rng=np.random.default_rng(seed)
 scores=[];graphs=[]
 for idx in range(N):
    P=random_net(n,rng,idx%2)
    try:a=measure(P,[.15,.5,.65,.9,1.,1.25])
    except np.linalg.LinAlgError:continue
    if a is not None:
       scores.append(a);graphs.append(P)
 print(len(scores),np.min(scores,axis=0))
 for j in range(7):
    k=np.argmin(np.array(scores)[:,j])
    if scores[k][j]<-1.e-6:
       print(j,scores[k],graphs[k],flush=True)

