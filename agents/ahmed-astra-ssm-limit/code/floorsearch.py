from fullmatrix import *
def parity(P,weights):
 n=len(P);X=seq(n)
 sig=1-2*X
 G=np.linalg.inv(np.eye(n)-P)
 GS=np.linalg.inv(np.eye(n)-sig[:,:,None]*P)
 k=1-P.sum(1)
 v=np.einsum('sij,sj->si',GS,sig*k)
 z=np.einsum('sij,sj->si',GS,sig*(k-2*weights))
 F=np.prod(np.where(X,v[:,None,:],1.),axis=-1)
 T=np.prod(np.where(X,z[:,None,:],1.),axis=-1)
 pi=np.linalg.solve(F,np.eye(1,len(X))[0])
 y=np.linalg.solve(T.T,np.ones(len(X)))
 if min(pi)<-1e-5 or max(abs(y))>1e6:raise ValueError
 odd=(1-z.T@((T@pi)*y))/2.
 mean=G@weights
 return mean,odd,(mean-odd)/2
def test2(P,mode):
 n=len(P)
 k=1-P.sum(1)
 weights=k*np.random.rand(n)
 if mode==1:weights=k*(np.random.rand(n)>.6)
 if mode==2:
    weights[:]=0
    j=np.random.randint(n);weights[j]=k[j]
 init,odd,b=parity(P,weights)
 i=np.random.randint(n)
 j=np.random.randint(n)
 if k[i]-weights[i]<1e-6:raise ValueError
 h=min(1.e-5,.1*(k[i]-weights[i]))
 T=P.copy();T[i,j]+=h
 m,o,d=parity(T,weights)
 ratio=(d-b)/(m-init+2.e-10)
 idx=np.argmin(ratio)
 return ratio[idx],i,j,idx,d[idx]-b[idx],m[idx]-init[idx],b[idx],weights.tolist()
if __name__=='__main__':
 np.random.seed(202)
 for mode in [1,0,3,2,5,4]:
    for n in [3,4,5]:
        best=0.
        for j in range(6000):
            P=rand(n,np.random.uniform(.2,4.),mode)
            try:R=test2(P,j%3)
            except Exception:continue
            if R[0]<best and R[4]<-1e-11:
                print('bad',mode,n,R,P.tolist(),flush=True)
                best=R[0]
                if best<-.01:break
        print('done',mode,n,best,flush=True)
