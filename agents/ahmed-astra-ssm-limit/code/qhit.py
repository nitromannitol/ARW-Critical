from fast_return import *
def testhit(P,W):
    n=len(P);D=np.where(~np.isin(np.arange(n),W))[0]
    X,p=stat(P)
    Q=P[np.ix_(D,D)]
    k=1-P.sum(1)[D]
    states=seq(len(D))
    S=1-2*states
    R=np.linalg.solve(np.eye(len(D))-S[:,:,None]*Q,S*k)
    F=np.prod(np.where(states,R[:,None,:],1.),axis=-1)
    a=np.linalg.solve(F.T,np.ones(len(F)))
    if np.max(abs(a))>1e8:raise ValueError('ill')
    w=(F@np.bincount(X[:,D].astype(int)@(2**np.arange(len(D))[::-1]),p,minlength=len(F)))*a
    q=np.ones(n);q[D]=1-w@R
    G=np.linalg.inv(np.eye(n)-P)
    bound=G[:,W].sum(1)
    if min(q)<-1e-6 or max(q-bound)>1e-6:raise ValueError('err')
    h=(P@q-q)
    return q,h,(h[D]/bound[D]**2).min()
if __name__=='__main__':
 for a in (1.,.9917,.5):
    for box in [(n,)for n in range(2,11)]+[(2,2),(2,3),(2,4),(3,3),(2,2,2)]:
        P=a*kernel(box)
        for W in [[0],[len(P)//2]]:
            try:
                q,h,m=testhit(P,W)
                print(box,a,W,'min',round(m,6),np.round(q,4),np.round(h,6),flush=True)
            except (ValueError,np.linalg.LinAlgError):pass
