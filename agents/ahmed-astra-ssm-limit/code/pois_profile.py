from poiscost import *
def test(box,r):
 P=kernel(box)*r
 n=len(P); x=0;y=n-1
 G=np.linalg.inv(np.eye(n)-P)
 X,p,A,B,R=op(P)
 H=A[x];N=len(p)
 F=np.linalg.solve(H.T-np.eye(N)-p[None,:], X-p@X)
 T=(A[y].T@F-F)/G[y,:]
 ix=T[:,x].argsort()
 for d in [ix[:3],ix[-3:]]:
    print(''.join([str(box),'<'+str(r)+'>']),' '.join(''.join('%d'%v for v in X[j])+':%.3f'%T[j,x] for j in d),flush=True)
for box in [[4],[6],[8],[2,3],[2,4],[3,3]]:
 for r in [.8,.992]:
    try:test(box,r)
    except Exception as e:print(e)
