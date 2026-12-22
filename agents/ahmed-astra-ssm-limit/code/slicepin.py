from slice import *
def explore(X,p):
    n=X.shape[1];best=-1;rec=0
    x=X.astype(np.int64)
    code=x@(2**np.arange(n))
    p=p[np.argsort(code)]
    for r in range(4,n+1):
        Z=np.array(list(itertools.product([0,1],repeat=r)))
        A=(Z.sum(1)[:,None]==np.arange(2,r-1)[None,:]).astype(float)
        for I in itertools.combinations(range(n),r):
            J=list(sorted(set(range(n))-set(I)))
            q=p.reshape([2]*n).transpose([n-1-i for i in J+list(I)]).reshape(-1,2**r)
            a=(q[:,None,:]*A.T[None,:,:])
            a/=a.sum(2)[:,:,None]
            b=a@Z
            z=Z.T@(a[:,:,:,None]*Z)-b[:,:,:,None]*b[:,:,None,:]
            for i in range(r):z[:,:,i,i]=-1
            m=z.max()
            if m>best:
                j,k,i,l=np.unravel_index(z.argmax(),z.shape)
                rec=(I,J,tuple(map(int,bin(2**len(J)+j)[3:])),k+2,I[i],I[l])
                best=m
    print(best,rec,flush=True)
if __name__=='__main__':
 for box in [(m,) for m in range(4,12)]+[(2,2),(2,3),(2,4),(3,3),(2,2,2)]:
    P=kernel(box)
    X,p=stat(P)
    print('box',box,end=' ',flush=True)
    explore(X,p)
