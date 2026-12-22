from pos import *
def ordered(P):
    H,p=stat(P);return p[np.argsort(H@(2**np.arange(len(P))[::-1]))][::-1]
def recover(Q,k,verbose=False,details=False):
    n=len(Q)
    g=np.linalg.solve(np.eye(n)-Q,k)
    if min(g)<1.e-7:raise ValueError("low")
    P=(Q*g[None,:])/g[:,None]
    H,p,A,B,R=op(P)
    N=len(p)
    # A is indexed by [site, end, start], K[x,y] ends full after adding x to 1-y
    K=np.ones((N,N));K[0]=0;K[0,-1]=1
    for i in range(n):
        r=2**i
        K[r:2*r]=K[:r]@A[n-1-i]
    K=K[:,::-1]
    y=np.prod(np.where(H,g[None,:],1.),axis=1)
    K=K*(y[:,None]/y[None,:])
    K[np.triu_indices(N)] = np.where(H[np.triu_indices(N)[0]].sum(1)<H[np.triu_indices(N)[1]].sum(1),0,K[np.triu_indices(N)])
    if np.linalg.cond(K)>1.e6:raise ValueError("cond")
    W=np.linalg.solve(K,np.ones(N))
    if verbose:
        print('Q',Q,'k',k,'g',g)
        print('K',np.round(K,4))
        print('W',np.round(W,5),'unmarked',np.round(ordered(Q)/ordered(Q)[0],5))
    if details: return H,W,K
    return H,W
if __name__=='__main__':
    for n in range(1,8):
        P=.97*kernel([n])
        k=1-P.sum(1); k[0]*=.01
        try:
            X,W=recover(P,k,n<4)
            try:p=op(P)[1][::-1]
            except ValueError:continue
            print('n',n,'min',min(W),'diff',min(W-p/p[0]),'norm',sum(W)*p[0],flush=True)
        except ValueError: continue
    np.random.seed(121)
    for n in range(2,6):
        for i in range(2000):
            P=np.random.dirichlet([.45]*(n+1),size=n)[:,:-1]
            P=P*(1-np.eye(n))
            k=(1-P.sum(1))*np.random.random(n)
            try:X,W=recover(P,k)
            except ValueError:continue
            if min(W)<-1.e-6:
                print('negative W',n,i,min(W));recover(P,k,n<5);break
            try:p=op(P)[1][::-1]
            except ValueError:continue
            if min(W-p/p[0])< -1.e-5 and i<1:
                print('diff',min(W-p/p[0]))
        else: print('OK',n,flush=True)
