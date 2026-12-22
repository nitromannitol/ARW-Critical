from pos import *
def exitweight(P,j):
    n=len(P)
    seq=np.array(list(itertools.product([0,1],repeat=n)))
    sign=1-2*seq
    val=np.linalg.solve(np.eye(n)[None,:,:]-sign[:,:,None]*P,sign*(1-P.sum(1)))
    F=np.prod(np.where(seq[None,:,:],val[:,None,:],1.),axis=-1)
    inv=np.linalg.inv(F)
    pi=inv[:,0]
    w=np.linalg.inv(np.eye(n)[None,:,:]-sign[:,:,None]*P)[:,:,j]*sign[:,j:j+1]
    dFpi=0
    for i in range(n):
        pos=seq[:,i]==1
        dFpi+=w[:,i]*((F[:,~pos]@(pi[pos])))
    return -inv@dFpi
def stats(P,j,steps=30):
    n=len(P);d=2**n
    S,pi=Q(P);X,_,A,_,_=op(P);DA=A-np.eye(d)[None,:,:]
    M=np.eye(d)[None,:,:]-S
    G=np.linalg.inv(np.eye(n)-P)
    H=exitweight(P,j)
    b=np.broadcast_to(H[None,:],(n,d)).copy();L=np.arange(n)
    best=0; path=['']*n;res=[]
    sel=np.array(list(itertools.product([0,1],repeat=n)))
    ok=np.where((P[j]>0)|(L==j))[0];b=b[ok];L=L[ok]
    for l in range(steps):
        B=b@S.transpose(0,2,1)
        T=np.max(DA@b.T/pi[None,:,None],axis=1).T/G[:,j]
        a=np.max(T[np.arange(len(L)),L])
        if a>best+1e-6:
            z=T[np.arange(len(L)),L].argmax()
            best=a;p=path[z]+'.'+str(L[z])
        res.append(a)
        ss=T[np.arange(len(L)),L]
        keep=np.argsort(-ss)[:100]
        ix,k=np.where(P[L[keep]]>0)
        ix=keep[ix]
        b=b[ix]-B[L[ix],ix]
        b=b-b.sum(1)[:,None]*pi
        path=[path[i]+str(L[i]) for i in ix];L=k
    print(n,j,round(best,7),p,np.round(res[:9],4),flush=True)
if __name__=='__main__':
 for box in [[n] for n in range(2,9)]+[[2,2],[3,2],[4,2]]:
    for a in [1,.97]:
        try:stats(a*kernel(box),0)
        except (ValueError,np.linalg.LinAlgError) as e:print('skip',e)
