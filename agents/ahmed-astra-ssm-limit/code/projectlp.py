from projbound import *
from pos import op
from scipy.optimize import linprog
def cal(P,j):
 n=len(P);X,pi,A,B,_=op(P)
 N=len(X); H=exitweight(P,j); G=np.linalg.inv(np.eye(n)-P)[:,j]
 R=A-np.eye(N)[None,:,:]; S=B-np.eye(N)[None,:,:]
 AA=R.reshape(-1,N)
 y=(pi[None,:]*G[:,None]).ravel()
 def support(c):
    res=linprog(-c[1:],A_ub=AA[:,1:],b_ub=y,bounds=(None,None),method='interior-point',options={'tol':1.e-10})
    if not res.success:raise ValueError(res.message)
    return -res.fun,np.r_[0.,res.x]
 for i in range(n):
    O=np.eye(N)[X[:,i]==0]+np.eye(N)[X[:,i]==1]
    targets=[H]+[support(np.random.randn(N//2)@O@R[i])[1] for _ in range(4)]
    q=[]
    for k,e in enumerate(targets):
        a=O@S[i];b=O@R[i]@e
        res=linprog(np.eye(1,N,N-1)[0],A_eq=np.c_[a[:-1,1:],np.zeros(N//2-1)],b_eq=b[:-1],A_ub=np.c_[AA[:,1:],-y],b_ub=0*y,bounds=(None,None),method='interior-point',options={'tol':1.e-9})
        q.append(round(res.fun,6))
    print(n,i,q,flush=True)
if __name__=='__main__':
 np.random.seed(38)
 for n in range(2,6):cal(.985*kernel([n]),0)
