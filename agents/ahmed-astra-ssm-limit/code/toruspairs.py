from itertools import product
import numpy as np
def check(a,U,c):
    n=len(U);V0=U
    H=c+sum(np.roll(U,-j) for j in range(a))
    f=H*(H-1)/2.
    G=np.roll(U,-a)
    v=f.mean()-np.roll(f,-1)
    V=np.arange(1,2**n)
    V=((V[:,None]&(1<<np.arange(n)))>0).astype(float)
    Y=sum(np.roll(V,-j,axis=1) for j in range(a))
    Y=Y-Y.min(1)[:,None]
    r=V@v+Y@(G*H+G*(G-1)/2)
    k=r.argmin()
    if r[k]<-1.e-5:
        print('fail',n,a,U,H,V[k],Y[k],r[k],flush=True)
        exit()
if __name__=='__main__':
 for n in range(2,11):
    print('size',n,flush=True)
    for a in range(1,n):
      if np.gcd(a,n)>1:continue
      for u in product(range(2),repeat=n):
        U=np.array(u)
        if U.sum()==0:continue
        H=sum(np.roll(U,-j) for j in range(a))
        check(a,U,-H.min())
