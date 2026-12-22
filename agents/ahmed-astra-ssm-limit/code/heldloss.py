from pos import *
def test(P):
    n=len(P);X,p,A,B,R=op(P)
    G=np.linalg.inv(np.eye(n)-P)
    if min(p)<1e-10:raise ValueError()
    out=np.zeros((4,n,n,n))
    for j in range(n):
        idx=np.flatnonzero(np.arange(n)!=j)
        Q=P[idx][:,idx]
        H,_,C,_,_=op(Q)
        U=np.linalg.inv(np.eye(n-1)-Q)
        q=p[X[:,j]==0]+p[X[:,j]==1]
        L=G[idx,j][:,None]*G[j,idx]/G[j,j]
        F=H@U
        J=(q-C@q)@F
        for l,(E,ref) in enumerate([(J,L),(J@Q,L),(J/(np.sum(U,1)[:,None]),L)]):
            if l==2:continue
            ratio=(ref-E)/np.maximum(ref,1e-9)
            ratio[:,np.max(ref,axis=0)<1e-8]=0
            ratio[ref<1e-8]=0
            out[l,j][np.ix_(idx,idx)]=ratio
            out[l+2,j][idx,idx]=np.diag(ratio)
    v=out.reshape(4,-1)
    return v.max(axis=1),[np.unravel_index(k,(n,n,n))for k in v.argmax(axis=1)]
if __name__=='__main__':
 np.random.seed(104)
 for shape in [[n] for n in range(2,9)]+[[2,2],[2,3],[2,4],[2,2,2]]:
    P=.98433*kernel(shape)
    try:print(shape,test(P),flush=True)
    except ValueError:pass
 for kind in ['bip','line','mixed','loop','biased','dir']:
    val=np.zeros(4);ps=[None]*4
    for z in range(2500):
        n=np.random.randint(3,7)
        P=np.random.random((n,n))**3
        if kind=='bip':P*=np.indices(P.shape).sum(0)%2
        if kind in ['line','biased']:P*=abs(np.arange(n)[:,None]-np.arange(n)[None,:])==1
        if kind=='mixed' or kind=='dir':P*=1-np.eye(n)
        if kind not in ['biased','dir']:
            P+=P.T.copy()
            P=.991*P/P.sum(1).max()
        else:P=.991*P/(P.sum(1)+np.random.random(n)**5)[:,None]
        try:a,w=test(P)
        except ValueError:continue
        for j in np.flatnonzero(a>val):ps[j]=(w[j],P.tolist())
        val=np.maximum(val,a)
    print(kind,val,flush=True)
    for j in [0,1,2,3]:
        if val[j]>1.0001:print('example',j,ps[j],flush=True)
