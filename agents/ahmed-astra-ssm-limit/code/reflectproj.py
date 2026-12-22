from linejoint import exitmatrix
import numpy as np
def prob(n,steps):
 p,A=exitmatrix(n,.5)
 b=p.reshape(1,-1)
 x=np.zeros((1,0),int)
 for l in range(steps):
    b=np.concatenate([b@m for m in A])
    x=np.concatenate([np.column_stack((x,np.full(len(x),i))) for i in range(len(A))])
    ids=b.sum(1)>1.e-15
    b=b[ids]
    x=x[ids]
 return b.sum(1),x
def test(n,l,old=None):
 if old is None:p,x=prob(n-1,l)
 else:p,x=old
 q,y=prob(n,l)
 t=np.r_[-p,q];w=np.r_[x,y]
 low=0
 print(n,l,len(t),flush=True)
 for a in np.random.randn(min(10000,max(40,10000000//len(t))),l):
    v=w@a
    ind=np.argsort(v)
    z=v[ind]*t[ind].cumsum()-(v[ind]*t[ind]).cumsum()
    if low>z.min():
        low=z.min()
        best=(a,v[ind][np.argmin(z)])
 print(n,l,'min',low,best if low< -1.e-9 else '',flush=True)
 return q,y
if __name__=='__main__':
 np.random.seed(1001)
 for l,m in [(2,7),(3,6),(4,5),(6,4)]:
    old=None
    for n in range(2,m):old=test(n,l,old)
