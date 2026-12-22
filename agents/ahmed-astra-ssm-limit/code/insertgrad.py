from insertpot import *
def dP(P):
 n=len(P);X=seq(n)
 Q=spec(P,np.arange(n))
 X,G,v,C,pi,grad,R,L=Q
 if pi.min()<1e-7:raise ValueError
 D=-np.einsum('sa,sj,si->jia',C[:,1:],1-v,R)
 est=np.einsum('sa,sj,si->jia',abs(C[:,1:]),1-v,abs(R))
 # [target,source,observable]
 return pi@X,D,est
def dr(P,x):
 n=len(P)
 G=np.linalg.inv(np.eye(n)-P)
 m,D,E=dP(P)
 A,Q=tr(P,[x])
 z,d,e=dP(Q)
 m[A]-=z
 T=np.eye(n)[A]
 C=T.copy()
 C[:,x]=P[A,x]/(1-P[x,x])
 B=T.copy()
 B[:,x]=P[x,A]/(1-P[x,x])
 D-=np.einsum('ai,bj,abc,ck->ijk',B,C,d,T)
 E+=np.einsum('ai,bj,abc,ck->ijk',B,C,e,T)
 g=m@G
 ref=G[:,None,:]*G[x,:,None]
 g0=G[:,None,:]*g[:,None]
 dg=D@G+g0
 z=2*dg-ref
 u=2*(ref-dg)
 err=E@G+abs(ref)
 q=np.stack([z,u])
 rat=q/(ref+1.e-11*err+1.e-10)
 I=np.unravel_index(rat.argmin(),rat.shape)
 a,i,j,l=I
 return rat[I],a,i,j,l,q[I],ref[i,j,l],err[i,j,l]
def diff(P,x,R):
    n=len(P);_,a,i,j,l,q,ref,err=R
    def val(P):
        G=np.linalg.inv(np.eye(n)-P);A,Q=tr(P,[x])
        m=mass(P,True);m[A]-=mass(Q,True)
        g=m@G
        return (2*g-G[x] if a==0 else 2*(G[x]-g))[l]
    h=min(1.e-4,.5*(1-P[j].sum()))
    T=P.copy();T[j,i]+=h
    return (val(T)-val(P))/h
if __name__=='__main__':
 np.random.seed(2008)
 for mode in [1,3,5,0,4,2,6,7,8]:
    best=np.inf;err=0
    for n in range(3,6):
        for it in range(4000 if n<5 else 3000):
           x=np.random.randint(n)
           if mode==6:P=kernel([n])*np.random.uniform(.1,.9999)
           elif mode==7:P=sym(n,np.random.uniform(.1,4.),0.,bool(it%2))
           elif mode==8:P=rand(n,np.random.uniform(.1,4.),1)*.3
           else:P=rand(n,np.random.uniform(.1,4.),mode)
           try:R=dr(P,x)
           except Exception:continue
           if R[0]<min(best,-1.e-4) and R[5]<-1.e-6:
              try:v=diff(P,x,R)
              except Exception:continue
              if v<.9*R[5]:
                  print('failed',mode,n,x,R,v,P.tolist(),flush=True)
                  best=R[0]
                  if best<-.02:break
              else:err+=1
        if best<-.02:break
    print('done',mode,best,err,flush=True)
