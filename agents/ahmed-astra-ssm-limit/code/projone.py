from projmark import *
from fullgrad import rand
def trial(P,steps=6):
 n=len(P);d=2**n
 S,pi=Q(P);X,_,A,_,_=op(P)
 M=np.eye(d)[None,:,:]-S
 G=np.linalg.inv(np.eye(n)-P)
 H=np.array([exitweight(P,j)for j in range(n)]).T
 if (pi<1e-7).any() or G.min()<1.e-6:raise ValueError
 f=np.einsum('qi,iqt->it',X,A)-X.T
 den=(X.T@pi)[:,None]*G
 ratio=f@H/den
 if np.max(ratio)>1.000001:raise ValueError
 if np.max(np.abs(f@pi))>1e-9:raise ValueError
 opt=np.max(ratio);up=np.max(np.abs(ratio))
 b=(f[:,None,:]@M[0])[...,None]
 b=f.copy();dest=np.arange(n)
 path=[str(l)for l in range(n)]
 winpath='';wp=None
 res=[opt]
 for step in range(steps):
    ind,Z=np.where(np.arange(n)!=dest[:,None])
    ok=np.array([P[z,int(path[k][0])]>0 for z,k in zip(Z,ind)])
    ind=ind[ok];Z=Z[ok]
    b=np.einsum('si,sij->sj',b[ind],M[Z])
    dest=dest[ind]
    path=[str(z)+path[k]for z,k in zip(Z,ind)]
    ratio=(b@H)/den[dest]
    if np.max(ratio)>opt:
       opt=ratio.max();z,j=np.unravel_index(np.argmax(ratio),ratio.shape)
       winpath=path[z];wp=j
    up=max(up,np.max(abs(ratio)))
    res.append(ratio.max())
    if len(ind)>80:
       keep=np.argsort(-np.max(abs(ratio),axis=1))[:80]
       path=[path[k]for k in keep];dest=dest[keep];b=b[keep]
 return opt,up,winpath,wp,np.round(res,7).tolist()
if __name__=='__main__':
 np.random.seed(4917)
 for mode in [1,5,3,0,4,2,6]:
    for n in [3,4,5,6]:
        best=-1;up=0
        for j in range(350 if n<6 else 100):
            P=rand(n,np.random.uniform(.3,3.1),mode) if mode!=6 else kernel([n])*np.random.uniform(.1,.999999)
            try:R=trial(P)
            except Exception as e:continue
            if R[0]>best:
                if R[0]>1.0001:print('fail',mode,n,j,R,P.tolist(),flush=True);best=R[0];break
                best=R[0]
            up=max(R[1],up)
        print('done',mode,n,best,up,flush=True)
