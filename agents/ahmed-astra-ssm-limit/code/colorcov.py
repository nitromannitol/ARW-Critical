from wind import *
def signed(D):
 n=int(np.log2(len(D)))
 w=(2.,None)
 for m in range(n,2,-1):
    X=2*(np.arange(2**m)[:,None]//2**np.arange(m)%2)-1.
    R=X*X.sum(1)[:,None]
    for arr in itertools.combinations(range(n),m):
        rest=list(set(range(n))-set(arr))
        mat=D.reshape([2]*n).transpose(rest+list(arr)).reshape(-1,2**m)
        p=mat*mat[:,::-1]
        c=(p@R)/p.sum(1)[:,None]
        j,k=np.unravel_index(c.argmin(),c.shape)
        if c[j,k]<w[0]:w=(c[j,k],(arr,j,m-1-k))
 return w
if __name__=='__main__':
 for n in range(3,12):
    print('interval',n,signed(law(n)),flush=True)
 np.random.seed(3881)
 for how in ['path','sym','directed','bip','line']:
    w=(2.,None)
    for r in range(4000):
        n=np.random.randint(3,7)
        if how in ['path','line']:
            P=np.zeros((n,n))
            for j in range(n-1):P[j,j+1]=P[j+1,j]=np.random.exponential()
        else:
            P=np.random.random((n,n))**3
            if how=='sym':P=P+P.T
            if how=='bip':P*=np.indices((n,n)).sum(0)%2
        if how=='line':P=P/P.sum(1).max()*.995
        else:P=P/(P.sum(1)[:,None]+np.random.random((n,1))**8)*.995
        X,p=stat(P)
        if min(p)<1.e-9:continue
        D=p[np.argsort(X@2**np.arange(n)[::-1])]
        t,q=signed(D)
        if t<w[0]:w=(t,(q,P.tolist()))
        if t<-1.e-5:break
    print(how,r,w,flush=True)
