from sym import *
import itertools
def probs(P,H,S):
 n=len(P)
 X=seq(n);sig=1-2*X
 pi=sorted_stat(P)
 m=16
 z=.45*np.exp(2j*np.pi*(np.arange(m)+.19)/m)
 t=sig[None,:,:]*np.where(S,z[:,None],1.)[:,None,:]
 y=np.linalg.solve(np.eye(n)-t[:,:,:,None]*P,t*(1-P.sum(1)))
 F=np.prod(np.where(X,y[:,:,None,:],1),axis=-1)
 if np.linalg.cond(F).max()>1.e7:raise ValueError()
 a=np.linalg.solve(F.transpose((0,2,1)),np.ones(F.shape[:2]))
 # E z^N from h, stationarity unmarked
 x=a*(F@pi)
 out=np.einsum('ms,msh->mh',x,np.prod(y[:,:,None,:]**H,axis=-1))
 f=np.fft.fft(out,axis=0)/m/z[0]**np.arange(m)[:,None]
 if abs(f[:7].imag).max()>2.e-8:raise ValueError()
 G=np.linalg.inv(np.eye(n)-P)
 r=H@G@S
 q=np.arange(0,7,2)
 vals=r[None,:]-q[:,None]+np.maximum(q[:,None]-q,0)@f[q].real
 if vals.min()<-2.e-6:raise ValueError()
 return vals
def run(P,S,i,j):
 n=len(P)
 H=seq(n)
 t=min(1-P[i].sum(),.05)
 if t<1.e-5:return None
 M=P.copy();M[i,j]+=t
 A=probs(P,H,S)
 B=probs(M,H,S)
 a,k=np.unravel_index((B-A).argmin(),A.shape)
 if B[a,k]<A[a,k]-1.e-7:
    return (a,H[k].tolist(),S.tolist(),i,j,t,A[a,k],B[a,k])
if __name__=='__main__':
 np.random.seed(182)
 for kind in ['path','bip','mixed','asym']:
  for n in (3,4):
    nn=0
    for it in range(250):
      P=sym(n,np.random.uniform(.4,3),.97*(it%3==2),kind=='path')
      if kind=='bip':
        P=P*((np.arange(n)[:,None]+np.arange(n))%2)
        P=P/P.sum(1).max()*.995
      if kind=='asym':
        P=np.exp(np.random.uniform(-3,3,size=(n,n)))*(1-np.eye(n))
        P=P/(P.sum(1)[:,None]+np.exp(np.random.uniform(-3,3,size=(n,1))))
      S=np.random.rand(n)<.3
      S[np.random.randint(n)]=True
      i,j=np.random.randint(n,size=2)
      try:
        R=run(P,S,i,j);nn+=1
      except (ArithmeticError,ValueError,np.linalg.LinAlgError):continue
      if R: print('failure',kind,n,R,P.tolist(),flush=True);break
    print(kind,n,'done',nn,flush=True)
