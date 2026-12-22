from fullgrad import *
def mass(P,use=False):
 n=len(P);X=seq(n)
 p=sorted_stat(P) if use else stationary(P)
 if min(p)<-1.e-8:raise ValueError
 return p@X
def tr(P,S):
 T=np.array(S,dtype=int); A=np.delete(np.arange(len(P)),T)
 return A,P[np.ix_(A,A)]+P[np.ix_(A,T)]@np.linalg.inv(np.eye(len(S))-P[np.ix_(T,T)])@P[np.ix_(T,A)]
def ins(P,i,j,use=False):
 n=len(P);G=np.linalg.inv(np.eye(n)-P)
 m=mass(P,use)
 B,v=tr(P,[i]); C,w=tr(P,[j]);D,x=tr(P,[i,j])
 z=np.zeros(n)
 z[B]=mass(v,use);r=m-z
 z[C]=mass(w,use);z[i]=z[i];z[j]=0
 z[D]-=mass(x,use);h=z
 g=r@G;f=h@G
 T=P[np.ix_(C,C)]
 m1=mass(T,use); B,U=tr(T,[list(C).index(i)]);m1[B]-=mass(U,use)
 k=np.zeros(n);k[C]=m1@np.linalg.inv(np.eye(n-1)-T)
 A=np.zeros(n);A[C]=np.linalg.inv(np.eye(n-1)-T)[list(C).index(i)]
 return np.array([g-f,g-k,G[i]-A-g+k,g/G[i]-k/np.maximum(1.e-12,A),G[i]-2*g-(A-2*k),2*g-G[i]-(2*k-A)])
if __name__=='__main__':
 np.random.seed(44)
 for mode in [6,7,3,1,5,0,4,2,8]:
    ok=[False]*6
    low=np.zeros(6)
    for n in range(3,8 if mode>=6 else 6):
        for it in range(40 if mode==6 else 1000 if n<6 else 120):
           i,j=np.random.choice(n,2,False)
           if mode==6:P=kernel([n])*.997
           elif mode==7:P=sym(n,np.random.uniform(.1,4.),0.,bool(it%2))
           elif mode==8:P=rand(n,np.random.uniform(.1,4.),1)*.3
           else:P=rand(n,np.random.uniform(.1,3.),mode)
           try:r=ins(P,i,j)
           except Exception:continue
           for k in range(6):
             u=np.max(r[k]) if k in [0,3] else -np.min(r[k])
             if u>1.e-7 and not ok[k]:
                 try:L=ins(P,i,j,True)
                 except Exception:continue
                 if abs(r[k]-L[k]).max()>1.e-8:continue
                 print('failed',mode,k,n,i,j,u,L[k].tolist(),P.tolist(),flush=True)
                 ok[k]=True
             low[k]=max(low[k],u)
           if all(ok):break
        if all(ok):break
    print('end',mode,ok,low,flush=True)
