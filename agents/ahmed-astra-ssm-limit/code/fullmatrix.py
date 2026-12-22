from fullgrad import *
def test(P):
 n=len(P)
 X=seq(n)
 sig=1-2*X
 G=np.linalg.inv(np.eye(n)-P)
 GS=np.linalg.inv(np.eye(n)-sig[:,:,None]*P)
 v=np.einsum('sij,sj->si',GS,sig*(1-P.sum(1)))
 F=np.prod(np.where(X,v[:,None,:],1.),axis=-1)
 T=((1-X)@X.T==0)*1.
 C=np.linalg.solve(F.T,T)
 pi=np.linalg.solve(F,np.eye(1,len(X))[0])
 if np.min(pi)<-1e-8:raise ValueError
 grad=np.array([np.prod(np.where(X*(np.arange(n)!=i),v[:,None,:],1.),axis=-1)@(pi*X[:,i]) for i in range(n)]).T
 R=np.einsum('si,sij,sj->sj',grad,GS,sig)
 H=((1-v)[:,:,None]*R[:,None,:]).reshape(len(pi),-1)
 D=(C.T@H).reshape(len(pi),n,n)
 err=(abs(C.T)@abs(H)).reshape(len(pi),n,n)
 ref=G-(1-X)[:,:,None]*np.linalg.inv(np.eye(n)-(1-X)[:,:,None]*P)*(1-X)[:,None,:]
 p=pi@T
 den=ref*p[:,None,None]
 ratio=D/(den+1e-11*err+1e-12)
 ratio[X.sum(1)<2]=-np.inf
 ratio=np.where(X[:,None,:]+X[:,:,None]>0,-np.inf,ratio)
 W,i,j=np.unravel_index(ratio.argmax(),ratio.shape)
 return ratio[W,i,j],W,j,i,p[W],D[W,i,j],ref[W,i,j],err[W,i,j]
def validate(P,Q):
 n=len(P)
 X=seq(n); _,W,i,j,p,e,r,_=Q
 col=(((1-X)@X[W])==0)*1.
 h=min(1.e-5,(1-P[i].sum())*.05)
 if h<1e-11:return False
 x=sorted_stat(P)@col
 T=P.copy();T[i,j]+=h
 y=sorted_stat(T)@col
 return (y-x)/h > (1.00001*r*x+2.e-13/h)
if __name__=='__main__':
 np.random.seed(514)
 for mode in [1,0,3,2,5,4]:
    for n in [4,5,6]:
        best=-1
        for j in range(2500 if n<6 else 800):
            P=rand(n,np.random.uniform(1.,6.),mode)
            try:R=test(P)
            except Exception:continue
            if R[0]>best:
                if R[0]>1.00001:
                    try:
                        if not validate(P,R):continue
                    except Exception:continue
                    print('bad',mode,n,R,P.tolist(),flush=True)
                    best=R[0];break
                best=R[0]
        print('done',mode,n,best,flush=True)
