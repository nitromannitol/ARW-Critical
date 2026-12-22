from projectlp import *
def test(P,j,x):
 n=len(P);X,pi,A,B,_=op(P)
 N=len(X); G=np.linalg.inv(np.eye(n)-P)
 R=A-np.eye(N)[None,:,:]; AA=R.reshape(-1,N)
 y=(pi[None,:]*G[:,None,j]).ravel()
 vals=[]
 for i in range(n):
    c=X[:,x]@R[i]
    res=linprog(-c[1:],A_ub=AA[:,1:],b_ub=y,bounds=(None,None),method='interior-point',options={'tol':1.e-9})
    if not res.success:raise ValueError(res.message)
    vals.append(-res.fun/(G[i,x]*G[x,j]))
 print(n,j,x,'ratio',np.round(vals,5),'Gxx',round(G[x,x],4),flush=True)
if __name__=='__main__':
 for n in range(2,8):
    for x in [n-1,n//2]:test(.9843*kernel([n]),0,x)
    test(.85*kernel([n]),0,n-1)
 for box in [[2,2],[2,3]]:
    test(.9843*kernel(box),0,np.prod(box)-1)
