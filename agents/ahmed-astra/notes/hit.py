from idla import *
def hitmat(n,x,c=1):
  d=inverseKernel(n,c)
  S=np.arange(2**n)
  O=(S>>x)&1
  # no-hit expansion: restricted idla coefficients on complementary with x an absorbing target,
  # x is occupied if ever included in any IDLA expansion
  S=S[O==0]
  h=np.eye(len(d))
  h[S]-=np.linalg.solve(d[S,:][:,S],d[S])
  return h
def addmat(n,x):
 N=2**n;A=np.zeros((N,N))
 if x<0 or x>=n:return np.eye(N)
 for i in range(N):
  if not i>>x&1:A[i,i|1<<x]=1;continue
  a=b=x
  while a>=0 and i>>a&1:a-=1
  while b<n and i>>b&1:b+=1
  A[i,i|1<<a if a>=0 else i]+=(b-x)/(b-a)
  A[i,i|1<<b if b<n else i]+=(x-a)/(b-a)
 return A
if __name__=='__main__':
 for n in range(1,9):
  for x in range(0,n//2+1):
   h=hitmat(n,x)
   if h.min()<-1e-10:
    i,j=np.unravel_index(h.argmin(),h.shape)
    print(n,x,h.min(),bin(i),bin(j),[(bin(k),round(float(a),4)) for k,a in enumerate(h[i]) if abs(a)>1e-8],flush=True)
