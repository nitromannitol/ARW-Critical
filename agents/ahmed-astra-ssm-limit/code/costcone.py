from pos import *
from scipy.optimize import linprog
def mat(P):
    X,p,A,B,R=op(P);n=len(P);d=len(X);G=np.linalg.inv(np.eye(n)-P)
    H=np.zeros((d,d,d)); H[0]=np.eye(d)
    for i in range(n):
        t=2**i; H[t:2*t]=A[n-i-1]@H[:t]
    F=X@G
    Z=(np.eye(d)-A.transpose(0,2,1))@F
    T=np.einsum('hkl,ikj->hijl',H,Z)
    return X,p,G,Z,T
def lp(P,x,j,depth=None,all=True):
    X,p,G,Z,T=mat(P)
    n=len(P);N=len(X)
    if depth is not None:T=T[X.sum(1)<=depth]
    f=X[:,x]-p@X[:,x]
    C=G[:,j,None]*G[j,None,:]/(G[x,j]*G[j,x])
    if all:C=np.ones_like(C)
    val=C+np.zeros(T.shape[:-1])
    U=T.reshape(-1,N)
    out=[]
    # primal equality in N-1 variables, all one sided sign choices
    for eps in [1,-1]:
        r=linprog(val.ravel(),A_eq=U[:,1:].T,b_eq=f[1:]*eps,method='interior-point',options={'tol':2.e-9,'maxiter':110})
        if r.success:
            w=r.x.reshape(val.shape)
            out.extend((round(r.fun,6),round(w.sum(),5),np.max(abs(r.x@U-f*eps))))
        else: out.extend([r.message[:10],0.,1.])
    return out
if __name__=='__main__':
    import warnings
    warnings.filterwarnings('ignore')
    for e in [.35,.85,.974]:
        for n in range(2,7):
            P=e*kernel([n])
            for k in [1,None]:
                for a in [True,False]:
                    try:print(n,e,k,a,lp(P,n-1,0,k,a),flush=True)
                    except Exception as t:print(str(t))
