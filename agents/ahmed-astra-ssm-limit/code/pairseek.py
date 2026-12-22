from pairgrad import *
import mpgrad
from mpmath import mp
def high(P,a,b,u,x):
 a,b,u,x=map(int,(a,b,u,x))
 n=len(P); P=mp.matrix([[mp.mpf(str(t)) for t in l] for l in P])
 V=list(itertools.product([0,1],repeat=n));m=len(V)
 K=(mp.eye(n)-P)*mp.ones(n,1)
 F=mp.zeros(m);D=mp.zeros(m);E=mp.zeros(m);U=mp.zeros(m)
 for k,z in enumerate(V):
    G=(mp.diag([1-2*j for j in z])-P)**(-1)
    v=G*K
    dv=G[:,a]*(v[b]-1)
    ev=G[:,x]*(v[u]-1)
    hv=G[:,a]*ev[b]+G[:,x]*dv[u]
    for l,w in enumerate(V):
        I=[j for j,r in enumerate(w) if r]
        F[k,l]=mp.fprod(v[j] for j in I)
        D[k,l]=mp.fsum(dv[j]*mp.fprod(v[i] for i in I if i!=j) for j in I)
        E[k,l]=mp.fsum(ev[j]*mp.fprod(v[i] for i in I if i!=j) for j in I)
        U[k,l]=mp.fsum(hv[j]*mp.fprod(v[i] for i in I if i!=j) for j in I)
        U[k,l]+=mp.fsum(dv[j]*ev[h]*mp.fprod(v[i] for i in I if i!=j and i!=h) for j in I for h in I if h!=j)
 p=mp.lu_solve(F,mp.eye(m)[:,0]);dp=mp.lu_solve(F,-D*p);ep=mp.lu_solve(F,-E*p)
 hp=mp.lu_solve(F,-U*p-D*ep-E*dp)
 X=mp.matrix(V);G=(mp.eye(n)-P)**-1
 return float((hp.T*X*G[:,x])[0]+(ep.T*X*G[:,a])[0]*G[b,x])
def score(P,a,b):
    n=len(P);G=np.linalg.inv(np.eye(n)-P)
    D=np.zeros((n,n));D[a,b]=1.
    F=mom(P+D*1.e-10j).imag/1.e-10
    G1=G[:,a,None]*G[b,None,:]
    R=G1@(G*G)+2*G@(G*G1)
    z=F/np.maximum(1.e-8,R)
    i,j=np.unravel_index(z.argmin(),z.shape)
    return z[i,j],i,j,F[i,j],R[i,j]
def search(n,mode,t):
 p=np.exp(np.random.uniform(-t,t,(n,n+1)))
 M=np.ones((n,n+1))
 if mode%2:M[:,:n]=1-np.eye(n)
 if mode>=4:M[:,:n]*=abs(np.arange(n)[:,None]-np.arange(n))<=1
 elif mode<2:M[:,:n]*=(np.random.rand(n,n)<.95)
 low=1.e10;p0=p.copy()
 a,b=np.random.randint(n,size=2)
 for step in range(70):
    if step:
        p=p0.copy()
        i,j=np.random.randint(n),np.random.randint(n+1)
        p[i,j]*=np.exp(np.random.uniform(-3.,3.))
    T=M*p
    if mode>=2:T[:,:n]+=T[:,:n].T
    P=T[:,:n]/T.sum(1)[:,None]
    if max(P.sum(1))>1.-1.e-4:continue
    try:z,i,j,u,r=score(P,a,b)
    except (ValueError,np.linalg.LinAlgError):continue
    if z<low and r>1.e-6:
        if z< -1.e-4:
            h=1.e-5;D=np.zeros((n,n));D[a,b]=1.
            try:w=(mom(P+D*h)-mom(P-D*h))[i,j]/(2*h)
            except (ValueError,np.linalg.LinAlgError):continue
            if abs(w-u)>max(1.e-8,abs(u)*.01):continue
            try:H=high(P,a,b,i,j)
            except (ValueError,ZeroDivisionError):continue
            if H<-1.e-11:
                print('high',n,mode,'a,b,i,x',a,b,i,j,'v',H,'ratio',H/r,P.tolist(),flush=True);return True
            continue
        low=z;p0=p
 return False
if __name__=='__main__':
 np.random.seed(8419)
 for n in [3,4,5]:
    for mode in [1,0,5,3,4,2]:
        for t in range(100):
            if search(n,mode,np.random.uniform(1.,4.3)):break
        print('done',n,mode,t,flush=True)
