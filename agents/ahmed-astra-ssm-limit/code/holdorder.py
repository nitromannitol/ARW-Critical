from intflow import *
from sym import sym
def prob(P):
 X,p=stat(P)
 use=(X@2**np.arange(len(P))).astype(int);q=np.zeros(len(p));q[use]=p
 return q
def test(P,j,t=1.e-4):
 u=prob(P);X=np.eye(len(P))[j]
 v=prob(P+t*X[:,None]*X)
 v0=(v-u)/t
 return flow(-v0)
if __name__=='__main__':
 np.random.seed(27)
 for n in range(2,11):
    print(n,test(kernel([n]),0),test(.95*kernel([n]),n//2),flush=True)
 for path in (True,False):
    for loop in (0.,.3):
       best=-1
       for z in range(300):
          n=np.random.randint(3,6)
          P=sym(n,np.random.uniform(.3,5),loop,path)*.998
          j=np.random.randint(0,n)
          w,q=test(P,j)
          if w>best:best=w;ee=(P.tolist(),j,q)
       print(path,loop,best,ee,flush=True)
