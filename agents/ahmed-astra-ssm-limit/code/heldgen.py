from pos import *
def test(P):
 n=len(P);X,p,A,B,R=op(P)
 if min(p)<1e-10:raise ValueError()
 worst=100; best=-100; wval=None
 for j in range(n):
  idx=np.flatnonzero(np.arange(n)!=j); Q=P[idx][:,idx]
  H,_,C,_,_=op(Q); U=np.linalg.inv(np.eye(n-1)-Q)
  q=p[X[:,j]==0]+p[X[:,j]==1]; F=H@U
  J=(q-C@q)@F
  E=(np.eye(n-1)-Q)@J
  if E.min()<worst:
   worst=E.min();wval=(j,E,J)
  best=max(best,E.max())
 return worst,best,wval
np.random.seed(2415)
for shape in [[n] for n in range(3,8)]+[[2,2],[2,3],[2,4],[2,2,2]]:
 try:
  w,b,z=test(.98433*kernel(shape));print(shape,w,b,z[0])
  if shape==[2,3]:print(z[1])
 except ValueError:pass
for i in range(300):
 P=np.random.random((5,5))**2;P+=P.T.copy();np.fill_diagonal(P,0)
 if i%2:P*=np.indices(P.shape).sum(0)%2
 P*=.99/P.sum(1).max()
 try:w,b,z=test(P)
 except ValueError:continue
 if w< -1e-10:print('failed',w,z[0],P,z[1]);break
