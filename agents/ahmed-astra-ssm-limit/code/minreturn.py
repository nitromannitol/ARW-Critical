from pos import *
def search(P):
    H,p,A,*_=op(P)
    n=len(P); m=len(p)
    kmax=6
    M=H.sum(1)
    L=np.arange(n+2); D=L[:,None,None]==(M[None,:]+1-M[:,None])
    E=A[:,None]*D
    best=-1; rec=None
    for k in range(2,kmax+1):
        # k-1 steps
        if k==2: Q=A
        else: Q=Q@A
        # start i, after j, before final l
        U=E@p
        W=E.sum(2)
        # P(A,B,S)
        T=np.zeros((n,n+2,n+2,k+n))
        for r in range(k+n):
            T[:,:,:,r]=U@(Q*(k-1+M[None,:]-M[:,None]==r)).transpose(0,2,1)@W.transpose(0,2,1)
        a,b,s=np.indices(T.shape[1:])
        for t in range(3,k+n):
            d=np.maximum(t-s,0)
            V=np.maximum(a-d,0)+np.minimum(b,d)
            J=(T*(np.maximum(V-2,0)-np.maximum(a-2,0))).sum((1,2,3))
            if max(J)>best:
                best=max(J)
                rec=(np.argmax(J),k,t,T[np.argmax(J)])
    return best,rec
if __name__=='__main__':
    np.random.seed(974)
    for n in [2,3,4,5]:
        for mode in ['undirected','directed']:
            best=-100
            for l in range(400):
                P=np.random.rand(n,n)**3
                if l%2:P*=1-np.eye(n)
                if mode=='undirected':P+=P.T.copy();P*=.994/P.sum(1).max()
                else:P*=.994/(P.sum(1)+np.random.rand(n)**4)[:,None]
                try:r,rs=search(P)
                except ValueError:continue
                if r>best:best=r;b=(rs[:3],P.tolist())
                if r>1e-5:break
            print(n,mode,best,b if best>1e-7 else '',flush=True)
