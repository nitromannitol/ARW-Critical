from cov import *
def two(n):
 q=subprocess.check_output(["work/twoholes",str(n)]).splitlines()
 U=np.loadtxt(io.BytesIO(b'\n'.join(q[:n])))
 V=np.loadtxt(io.BytesIO(b'\n'.join(q[n:])))
 a=np.linalg.solve(U[:,1:],1-U[:,0])
 z=np.linalg.solve(V[:,n+1:],1-V[:,:n+1]@np.r_[1,a])
 b=np.zeros((n,n));b[np.triu_indices(n,1)]=z;b+=b.T
 return a,b
for n in (4,7,9,10,12,14,15,16,17,18,19):
 a,b=two(n)
 if n<=10:
    X,p=stat(kernel([n]));X=1-X
    u=X.sum(1); mask=u==1
    t=X[mask].T@p[mask]/p.max();mask=u==2
    Z=X[mask].T@(p[mask,None]*X[mask])/p.max();np.fill_diagonal(Z,0)
    print('test',n,abs(a-t).max(),abs(b-Z).max())
 K=1-b/np.outer(a,a)
 ev=np.linalg.eigh(K)
 print('n',n,'min',ev[0][0],'ac',a[n//2],'Kcenter',np.round(K[n//2,:n//2+1],4),'vec',np.round(ev[1][:,0],3),flush=True)
