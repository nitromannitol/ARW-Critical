import numpy as np
from scipy.optimize import linprog
def test(n,a,U,c):
 q=U.mean()
 H=c+sum(np.roll(U,-j) for j in range(a))
 f=1.*(H>0)
 J=sum(np.roll(np.eye(n),-j,axis=0) for j in range(a))
 A=np.column_stack([J,np.ones(n)])
 v=np.r_[np.roll(f,-1)-f.mean()+q*a,q*n]
 r=linprog(v,A_ub=-A,b_ub=np.zeros(n),A_eq=np.vstack([A[H==0],np.r_[np.ones(n),0]]),b_eq=np.r_[np.zeros((H==0).sum()),1.],bounds=[(0,None)]*n+[(None,None)],method='interior-point')
 if r.success and r.fun< -1.e-6:
    print(n,a,U,c,H,np.round(r.x,3),np.round(A@r.x,3),r.fun,flush=True)
    raise SystemExit()
np.random.seed(3151)
for n in range(3,16):
 print(n,flush=True)
 for j in range(500):
    a=np.random.randint(1,n)
    if np.gcd(a,n)>1:continue
    U=np.random.randint(0,1+np.random.randint(1,4),size=n)
    h=sum(np.roll(U,-j) for j in range(a))
    if h.max()>h.min():test(n,a,U,-h.min())
