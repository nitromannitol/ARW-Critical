from cov import *
from fast_return import seq
def matrices(P):
 n=len(P);N=2**n;I=np.eye(N);X=seq(n)
 E=I[None,:,:]
 A=np.array([I[:,np.bitwise_xor(np.arange(N),2**(n-1-j))] for j in range(n)])
 J=[np.flatnonzero(1-row) for row in X.T]
 alpha=1-P.sum(1)
 for u in range(2000):
    old=A.copy()
    for j in range(n):
        B=(P[j]@A.reshape(n,-1)).reshape(N,N)+alpha[j]*I
        A[j][:,X[:,j]>0]=B@B[:,J[j]]
    if np.max(abs(A-old))<1.e-14:break
 return A
def functions(n,points):
 P=kernel([n]);P[0,0]+=.5
 X,p=stat(P);v=2**np.arange(n)[::-1];p=p[np.argsort(X@v)]
 A=matrices(P)[-1]; X=seq(n).sum(1)
 print('res',n,np.max(abs(A@p-p)),flush=True)
 f=[];M=[np.eye(len(p))]
 for i in range(100):M.append(A@M[-1])
 for P in points:
    m=max(t[1] for t in P);R=0.
    for j in range(n):
        v=p
        k=P[0][0]
        for u,a in P:
            if k<u:v=M[u-k]@v
            v=v*(X+a<=m+j)
            k=u
        R+=1.-v.sum()
    f.append(R-X@p)
 return np.array(f)
if __name__=='__main__':
 points=[[(0,0),(j,m)] for j in range(1,51) for m in range(-5,min(6,j+1))]
 for ls in (2,3,4):
    for t in itertools.combinations(range(1,7),ls):
        for m in itertools.product([-1,0,1],repeat=ls):
            points.append([(0,0)]+list(zip(t,m)))
 base=0.
 for n in range(1,8):
    f=functions(n,points)
    D=f-base;it=np.argmin(D)
    print('n',n,'min',D[it],points[it],np.round(D[:36],4),flush=True)
    base=f
