from hit import *
def matrices(n,s=.5):
  N=2**n;s=np.broadcast_to(s,n)
  D=inverseKernel(n,(1-s)/s);K=np.linalg.inv(D);J=np.eye(N)
  def Q(X):
    o=np.arange(N);o=o[o&X==0]
    q=np.zeros((N,N))
    q[o]=np.linalg.solve(D[o,:][:,o],D[o])
    return q
  return D,K,Q,[J-s[i]*Q(1<<i) for i in range(n)]
def pathcheck(n,depth=4,s=.5,near=True):
   D,K,Q,P=matrices(n,s)
   E=[Q(1<<j)@K for j in range(n)]
   def rec(M,i,seq):
     e=M@E[i]
     if e.min()<-1e-10:
       a,b=np.unravel_index(e.argmin(),e.shape)
       return (seq+(i,),bin(a),bin(b),e.min(),M[a]@E[i])
     if len(seq)+1>=depth:return
     M=M@P[i]
     for j in range(n):
       if (near and abs(i-j)!=1) or i==j:continue
       r=rec(M,j,seq+(i,))
       if r:return r
   for j in range(n):
     r=rec(np.eye(2**n),j,())
     if r:return r
def totalpathcheck(n,s=.5):
   D,K,Q,P=matrices(n,s)
   E=[Q(1<<j)@K for j in range(n)]
   N=2**n;R=np.eye(n*N)
   for i in range(n):
     for j in [i-1,i+1]:
       if j<0 or j>=n:continue
       R[i*N:(i+1)*N,j*N:(j+1)*N]-=P[i]/2
   R=np.linalg.inv(R)
   for i in range(n):
     for j in range(n):
       e=R[i*N:(i+1)*N,j*N:(j+1)*N]@E[j]
       if e.min()<-1e-10:
         a,b=np.unravel_index(e.argmin(),e.shape)
         return (i,j,bin(a),bin(b),e.min())
if __name__=='__main__':
 for n in range(2,8):
   print(n,pathcheck(n,6),totalpathcheck(n))

