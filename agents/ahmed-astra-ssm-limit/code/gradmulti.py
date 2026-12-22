from gradscan import *
def score(P,by=False):
    n=len(P)
    X,G,v,C,pi,grad,R,L=spec(P,[0])
    F=np.prod(np.where(X[None,:,:],v[:,None,:],1.),axis=-1)
    if pi.min()<1.e-8 or np.linalg.cond(F)>1.e9:raise ValueError
    D=np.linalg.solve(F,np.einsum('sj,si->sji',1-v,R).reshape(len(pi),-1)).reshape(len(pi),n,n)
    best=0; data=None
    for l in range(1,n):
      for C in itertools.combinations(range(n),l):
        S=np.array(C)
        T=np.delete(np.arange(n),S)
        H=np.linalg.inv(np.eye(len(T))-P[np.ix_(T,T)])
        reference=G[np.ix_(T,T)]-H
        ind=(X[:,S]@(2**np.arange(l))).astype(int)
        probs=np.bincount(ind,weights=pi)
        grad=np.zeros((len(probs),len(T),len(T)))
        np.add.at(grad,ind,D[:,T][:,:,T])
        if by:grad=(grad+grad.transpose(0,2,1))/2
        ref=np.maximum(reference,1.e-8)[None,:,:]*probs[:,None,None]
        vals=grad/ref
        if by:vals=vals*(P[np.ix_(T,T)]>0)[None,:,:]
        h,j,i=np.unravel_index(vals.argmax(),vals.shape)
        if vals[h,j,i]>best:
            best=vals[h,j,i]
            data=(C,h,T[i],T[j],probs[h],grad[h,j,i],ref[h,j,i])
    return best,data
if __name__=='__main__':
 np.random.seed(231)
 for by in [False,True]:
    for kind in ['path','bip','mixed','loop','grid']:
      for n in [3,4,5,6]:
        best=0
        for j in range({3:1000,4:1500,5:1000,6:300}[n]):
            P=sym(n,np.random.uniform(.5,4),.995*(kind=='loop'),kind=='path')
            if kind=='bip':
                mask=np.arange(n)%2
                P=P*(mask[None,:]!=mask[:,None])
                P=P/P.sum(axis=1).max()*.995
            if kind=='grid':P=kernel([n])*np.random.uniform(.4,.999)
            try:R=score(P,by)
            except Exception:continue
            if R[0]>best:
                if R[0]>1.001 and R[1][-1]>1e-6:
                    print('failure',by,kind,n,R,P.tolist(),flush=True)
                    best=R[0];break
                if R[0]<1.001:best=R[0]
        print('done',by,kind,n,best,flush=True)
