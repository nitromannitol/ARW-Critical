from finite import *
def fullspec(g):
  m=np.arange(g.N)[:,None]>>np.arange(g.n)&1
  H=np.zeros((g.N,g.n))
  for D in range(g.N):
      I=m[D]==0
      H[D,I]=np.linalg.solve(np.eye(g.n)[I,:][:,I]-g.P[I,:][:,I],g.exit[I])
  r=H+g.c[None,:]*(H-H@g.P.T-g.exit[None,:])
  r=np.where(m==1,-g.c[None,:]*(H@g.P.T+g.exit),H)
  Q=np.ones((g.N,g.N))
  for i in range(g.n):
       Q[:,m[:,i]==0]/=r[:,i,None]
  return np.linalg.inv(Q.T)@np.array([[float(i&j==j) for j in range(g.N)] for i in range(g.N)]),H,Q

def test(g,i):
  b=np.r_[np.delete(g.P[i],i),g.exit[i]]
  T=g.remove(i); U=Graph(sub(g.P,i),T.c,np.delete(g.exit,i))
  A=np.array([T.add(d,b) for d in T.D])
  C=np.array([U.add(d,b) for d in U.D])
  D=np.eye(T.N)-C@np.linalg.inv(A)
  s=1/(1+g.c[i]);u=1-s
  v=U.pi@np.linalg.inv(np.eye(T.N)-u*D)
  w=v@(np.eye(T.N)-D)
  x=-v@C
  def grade(j):
    J=Graph(sub(T.P,j),np.delete(T.c,j),np.delete(T.exit,j))
    K=Graph(sub(U.P,j),np.delete(U.c,j),np.delete(U.exit,j))
    row=np.r_[np.delete(T.P[j],j),T.exit[j]]
    L0=np.array([K.add(d,np.r_[np.delete(U.P[j],j),U.exit[j]]) for d in K.D])
    J0=np.array([J.add(d,row) for d in J.D])
    B=np.array([J.add(d,np.delete(b,j)) for d in J.D])
    diff=J0-L0;L1=diff@np.linalg.inv(B)
    p=fold(w,j,1)@diff
    r=fold(x,j,1)@L1
    return [-p.min(),(p+r).max(),(p*.5+r).max(),T.q(w,j).max()]
  return np.max([grade(j) for j in range(T.n)],axis=0)
np.random.seed(213)
for n in range(2,7):
 mn=[]
 for r in range(65):
  g=rand(n,np.exp(np.random.uniform(-1,1,n)),r%2)
  g=Graph(g.P*.93,g.c)
  vals=test(g,0)
  mn.append(vals)
  if vals[3]>.0000001:
   print(g.P,g.c,vals);break
 print(n,np.max(mn,axis=0))
