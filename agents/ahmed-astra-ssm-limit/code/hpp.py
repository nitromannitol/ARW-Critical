from cov import *
def test(P):
 X,p=stat(P)
 n=len(P); eig=((-1.)**((1-X)@(1-X).T))@p
 print('minmom',np.min(eig))
 worst=1.
 for i in range((n+1)//2):
    L=np.where(X[:,i]==1)[0]
    V=X[L]
    W=V.copy();W[:,i]=0
    wl=2**np.arange(n)
    ids=np.argsort((X@wl))
    l=ids[(W@wl).astype(int)]
    a=p[L];b=p[l]
    y=np.ones(n)
    for s in range(20):
        Z=(np.exp(np.random.randn(500,n)*1.5)*np.sign(np.random.randn(500,n)))*1j
        Z[:,i]=1.
        F=np.prod(np.where(V[None,:,:],Z[:,None,:],1.),axis=-1)
        q=(F@a)/(F@b)
        argmax=np.argmax(np.abs(np.angle(q)))
        ang=abs(np.angle(q[argmax]))
        if ang>worst:
            worst=ang; zz=Z[argmax];r=i
    if worst>1.574:break
 print('n',n,worst, *( (r,np.round(zz.imag,4)) if worst>1.574 else ()),flush=True)
if __name__=='__main__':
 np.random.seed(24)
 for box in [[n] for n in range(3,10)]+[[2,2],[2,3],[2,2,2],[3,3]]:test(kernel(box))
