import itertools, numpy as np,sys
from cov import *
def structure(P,k,deriv=0,tol=1.e-13):
    # formal iteration from A_i e_x at empty i deterministic else product
    n=len(P);H=np.array(list(itertools.product((0,1), repeat=n)))
    M=len(H);N=2**np.arange(n)[::-1]
    a=np.zeros((n,M,M))
    s=np.arange(M)
    for i in range(n):
        J=s[H[:,i]==0]
        a[i,J+N[i],J]=1.
    d=np.zeros_like(a)
    y=np.eye(M)
    for epoch in range(2000):
        b=(P@a.reshape(n,-1)).reshape(n,M,M)+k[:,None,None]*y
        c=(P@d.reshape(n,-1)).reshape(n,M,M)+np.eye(n)[deriv,:,None,None]*y
        t=b@b;v=b@c+c@b
        e=0.
        for i in range(n):
            J=s[H[:,i]==0]
            L=J+N[i]
            e=max(e,np.max(abs(v[i,:,J]-d[i,:,L])),np.max(abs(t[i,:,J]-a[i,:,L])))
            a[i,:,L]=t[i,:,J]
            d[i,:,L]=v[i,:,J]
        if e<tol:
            break
    if e>tol:raise ValueError("slow")
    K=np.zeros((M,M));K[0,-1]=1.;U=np.zeros((M,M))
    for i in range(n):
        m=2**i
        K[m:2*m]=K[:m]@a[n-1-i]
        U[m:2*m]=K[:m]@d[n-1-i]+U[:m]@a[n-1-i]
    inv=np.linalg.inv(K);L=inv@U
    B=inv@d.transpose((0,2,1))@K
    W=inv@np.ones(M)
    return H,K,a,d,L,B,W
def grad(P,k,j,verbose=False):
    X,K,a,d,L,B,W=structure(P,k,j)
    if verbose:
        print('P',P,'k',k)
        print('K')
        print(np.round(K,4))
        print('L')
        print(np.round(L,6))
        print('L*W',np.round(L@W,5))
        print('B',np.round(B,4))
    return [L.min(),min(L@W),B.min(),min(W)]
if __name__=='__main__':
    np.random.seed(123)
    for n in range(2,7):
        P=.88*kernel([n])
        k=.85*(1-P.sum(1))
        print(n,grad(P,k,0,n==3),flush=True)
    for n in range(2,6):
        best=np.zeros(4);arg=None
        for i in range(240):
            P=np.random.dirichlet([.7]*(n+1),size=n)[:,:-1]
            P=P*(1.-np.eye(n))*.985
            k=(1-P.sum(1))*(.1+.8*np.random.random(n))
            try:Z=np.array(grad(P,k,0))
            except (ValueError,np.linalg.LinAlgError):continue
            if Z[0]<best[0]:arg=P,k
            best=np.minimum(best,Z)
        print('best',n,best,flush=True)
        if best[0]<-1.e-8: print(arg,flush=True)
