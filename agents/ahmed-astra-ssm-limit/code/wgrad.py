from avoid import *
def grad(P,k,j,verbose=False):
    n=len(P);X,W,K=recover(P,k,False,True)
    e=1.e-5*np.eye(n)[j]
    T=(recover(P,k+e,False,True)[2]-recover(P,k-e,False,True)[2])/(2.e-5)
    L=np.linalg.solve(K,T)
    if verbose:
        print('K')
        print(np.round(K,4))
        print('L')
        print(np.round(L,4))
        print('L*W',np.round(L@W,5))
    return [L.min(),min(L@W),max(L@W)]
if __name__=='__main__':
    np.random.seed(123)
    for n in range(2,7):
        P=.88*kernel([n])
        k=.85*(1-P.sum(1))
        print(n,grad(P,k,0,n<4))
    for n in range(2,6):
        best=np.array([0.,0.,1.e3]);arg=None
        for i in range(900):
            P=np.random.dirichlet([.7]*(n+1),size=n)[:,:-1]
            P=P*(1.-np.eye(n))*.985
            k=(1-P.sum(1))*(.1+.8*np.random.random(n))
            try:Z=np.array(grad(P,k,0))
            except (ValueError,np.linalg.LinAlgError):continue
            if Z[1]<best[1]:
                arg=P,k
            best=np.minimum(best,Z)
        print('best',n,best,flush=True)
        if best[1]<-1.e-5:
            print(arg)
