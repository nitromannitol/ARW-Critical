from cov import *
def cond(P):
 X,p=stat(P); n=len(P)
 W=p[np.argsort((1-X)@(2**np.arange(n)))]/max(p)
 U=np.arange(2**n)
 A=U[:,None]&U[None,:];B=U[:,None]|U[None,:]
 D=np.log(W[B])+np.log(W[A])-np.log(W[:,None])-np.log(W[None,:])
 E=np.where(A==0,D,-1000)
 R=np.where((A==0)&(U[:,None]!=0)&(U[None,:]!=0),D,-1000)
 print(n,'max',D.max(),np.unravel_index(D.argmax(),A.shape),'disj',R.max(),np.unravel_index(R.argmax(),A.shape),flush=True)
for box in [[n] for n in range(2,12)]+[[2,2],[2,3],[2,4],[2,5],[3,3],[2,2,2]]:cond(kernel(box))
