from pos import *
from sym import sym
def check(P):
    n=len(P);X,p,A,B,R=op(P)
    if min(p)<1e-10:return -1
    G=np.linalg.inv(np.eye(n)-P)
    F=X@G
    U=(G[:,None,:]+F-A.transpose(0,2,1)@F)/G[:,None,:]
    sign=1-2*X;k=1-P.sum(1)
    g0=np.linalg.inv(np.eye(n)[None,:,:]-sign[:,:,None]*P)
    val=(g0@(sign*k)[:,:,None])[:,:,0]
    fr=np.prod(np.where(X[None,:,:],val[:,None,:],1.),axis=-1)
    if np.linalg.cond(fr)>8e5:return -1
    H1=0
    for i in range(n):
       pos=X[:,i]==1
       H1+=g0[:,i,:]*sign*(fr[:,~pos]@p[pos])[:,None]
    H1[0]=0
    H=-np.linalg.solve(fr,H1)
    V=1+(H-A@H)/p[None,:,None]/G[:,None,:]
    if U.min()<-1e-6 or V.min()<-1e-5:return -1
    return np.max((np.einsum('iqj,jqi,q->ij',U,V,p))*(1-np.eye(n)))
if __name__=='__main__':
    np.random.seed(7341)
    for path in (True,False):
      for loop in (0.,.5):
       for n in range(3,7):
        best=-1
        for j in range(1500 if n<6 else 500):
          P=sym(n,np.random.uniform(.3,5),loop,path)
          try:m=check(P)
          except ValueError:continue
          if m>best:best=m;P0=P
        print(path,loop,n,best,P0.tolist() if best>1 else '-',flush=True)
