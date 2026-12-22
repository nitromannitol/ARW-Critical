from gradscan import *
def single(P):
    n=len(P)
    D,b,G=mat(P,np.arange(n))
    ref=G.T[:,:,None]*G[:,None,:]/2.
    v=-D/np.maximum(1.e-8,ref)
    x,j,i=np.unravel_index(v.argmax(),v.shape)
    return v[x,j,i],x,i,j,D[x,j,i],ref[x,j,i]
def check(P,R):
    v,x,i,j,D,ref=R
    h=min(.00001,(1-P[i].sum())*.7)
    T=P.copy()
    T[i,j]+=h
    d=((sorted_stat(T)-sorted_stat(P))@seq(len(P))[:,x])/h
    return h*ref>1.e-10 and abs(D+d)<.01*abs(D),d
if __name__=='__main__':
 np.random.seed(751)
 for kind in ['grid','loop','mixed','bip','path','asym']:
  for n in list(range(2,7)):
    best=0.
    for it in range(3000 if kind!='grid' else 31):
      P=sym(n,np.random.uniform(.5,4),.995*(kind=='loop'),kind=='path')
      if kind=='bip':
        P=P*((np.arange(n)[:,None]+np.arange(n))%2)
        P=P/P.sum(1).max()*.995
      if kind=='grid':
        P=kernel([n])*(.998-.03*it)
      if kind=='asym':
        P=np.exp(np.random.uniform(-3,3,size=(n,n)))*(1-np.eye(n))
        P=P/(P.sum(1)[:,None]+np.exp(np.random.uniform(-3,3,size=(n,1))))
      try:
        R=single(P)
        if R[0]>max(1.0001,best):
            valid,q=check(P,R)
            if valid:
               print('failure',kind,n,R,q,P.tolist(),flush=True)
               best=R[0];break
        if R[0]<=1.0001:best=max(best,R[0])
      except (ArithmeticError,ValueError,np.linalg.LinAlgError):continue
    print(kind,n,best,flush=True)
