from pos import *
def runs(P,ex=True):
    n=len(P);X,p,A,B,R=op(P)
    if min(p)<1e-11:raise ValueError()
    G=np.linalg.inv(np.eye(n)-P)
    F=X@G
    U=G[:,None,:]+F-A.transpose(0,2,1)@F
    sign=1-2*X;k=1-P.sum(1)
    g0=np.linalg.inv(np.eye(n)[None,:,:]-sign[:,:,None]*P)
    val=(g0@(sign*k)[:,:,None])[:,:,0]
    fr=np.prod(np.where(X[None,:,:],val[:,None,:],1.),axis=-1)
    if np.linalg.cond(fr)>1e6:raise ValueError()
    H1=0
    for i in range(n):
       pos=X[:,i]==1
       H1+=g0[:,i,:]*(sign if ex else val)*(fr[:,~pos]@p[pos])[:,None]
    H1[0]=0
    H=-np.linalg.solve(fr,H1)
    V=p[None,:,None]*G[:,None,:]+H-A@H
    if U.min()<-1.e-6 or V.min()<-1.e-6:raise ValueError()
    # v_xj u_iw
    serie=np.einsum('xaj,iaw->xjiw',V,U)
    ref=G[:,:,None,None]*G[None,None,:,:]
    return G,serie,ref
def pick(P,ex=True):
    G,M,N=runs(P,ex)
    n=len(P);x,j,i,w=np.indices(M.shape)
    R=(M+1e-10)/(N+1.e-10)
    R[(N<1e-8)|(M<0)]=0
    mask=j==i
    target=x==w
    filt=target&(x!=i)&(x!=j)
    def best(m):
        z=np.unravel_index((R*m).argmax(),R.shape)
        return (R[z],tuple(int(k)for k in z),M[z],N[z])
    return [best(m) for m in [mask&target,mask&filt,target,filt,np.ones_like(R),filt&(P[i,j]>0)]]
if __name__=='__main__':
 np.random.seed(145561)
 for ex in [True,False]:
    for shape in [[n] for n in range(2,9)]+[[2,2],[2,3],[2,4],[2,2,2]]:
        P=.9957*kernel(shape)
        try:print(ex,shape,np.round([z[0] for z in pick(P,ex)],7),flush=True)
        except ValueError:pass
    for kind in ['loop','bip','line','mixed','biased','dir']:
        val=np.zeros(6);ps=[None]*6
        for z in range(1200):
            n=np.random.randint(2,6)
            P=np.random.random((n,n))**4
            if kind=='bip':P*=np.indices(P.shape).sum(0)%2
            if kind in ['line','biased']:P*=abs(np.arange(n)[:,None]-np.arange(n)[None,:])==1
            if kind=='mixed':P*=1-np.eye(n)
            if kind not in ['biased','dir']:
                P+=P.T.copy()
                P=.991*P/P.sum(1).max()
            else:P=.991*P/(P.sum(1)+np.random.random(n)**5)[:,None]
            try:c=pick(P,ex)
            except ValueError:continue
            a=np.array([k[0] for k in c])
            for j in np.flatnonzero(a>val):ps[j]=(c[j],P.tolist())
            val=np.maximum(val,a)
        print(ex,kind,np.round(val,6),flush=True)
        for i in [1,3,5]:
            if val[i]>1.00003:print('example',i,ps[i],flush=True)
