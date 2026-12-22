from coverpin import *
from fast_return import seq
def vario(d):
    d=d/d.sum(1)[:,None]
    N=int(np.log2(d.shape[1]))
    X=seq(N)
    x=d@X
    C=(X.T[None,:,:]*d[:,None,:])@X-x[:,:,None]*x[:,None,:]
    sig=np.sqrt(x*(1.-x))
    G=C/(sig[:,:,None]*sig[:,None,:])
    ev=np.linalg.eigvalsh(G)[:,-1]
    l=np.sum(abs(G),axis=1).max(1)
    e=np.linalg.eigvalsh(C/x[:,:,None]**.5/x[:,None,:]**.5)[:,-1]
    return np.array([ev,l,e]).T
def evalpin(P,all=False):
    X,p=stat(P)
    n=len(P)
    p=p[np.argsort(X@2**np.arange(n)[::-1])].reshape([2]*n)
    best=np.zeros(3);w=[None]*3
    if all:
        subs=(np.flatnonzero(x).tolist() for x in seq(n))
    else:
        perm=np.random.permutation(n).tolist()
        subs=[perm[:i] for i in range(n-1)]
    for s in subs:
        if len(s)>=n-1:continue
        t=s+[i for i in range(n)if i not in s]
        d=p.transpose(t).reshape(2**len(s),-1)
        k=np.where(d.min(1)>1.e-10)[0]
        if len(k)==0:continue
        v=vario(d[k])
        for j in range(3):
            a=np.argmax(v[:,j])
            if v[a,j]>best[j]:w[j]=(s,k[a]);best[j]=v[a,j]
    return best,w
if __name__=='__main__':
 np.random.seed(381)
 for box in [[i]for i in range(3,12)]+[[2,3],[3,3],[2,2,2],[2,5]]:
    P=kernel(box)
    print(box,evalpin(P,True),flush=True)
 for how in ['path','sym','directed']:
    best=np.zeros(3);w=[None]*3
    for r in range(2400):
        n=np.random.randint(3,8)
        if how=='path':
            P=np.zeros((n,n))
            for j in range(n-1):P[j,j+1]=P[j+1,j]=np.random.exponential()
        else:
            P=np.random.random((n,n))**4
            if how=='sym':P=P+P.T
        P=P/(P.sum(1)[:,None]+np.random.random((n,1))**7)
        P*=.995
        try:B,W=evalpin(P)
        except (ValueError,RuntimeError):continue
        for j in range(3):
            if B[j]>best[j]:w[j]=(W[j],P.tolist());best[j]=B[j]
    print(how,best,w,flush=True)
