from cov import *
import scipy.sparse as sp
import scipy.optimize as opt
def matching(X,p):
    n=X.shape[1]
    m=(X.shape[0],)
    A=X@(2**np.arange(n))
    idx=np.argsort(A)
    H=X.sum(1)
    for k in range(n):
        rows=np.where(H==k)[0]
        cols=np.where(H==k+1)[0]
        R,I=np.nonzero(X[rows]==0)
        C=np.searchsorted(cols,idx[(A[rows[R]]+2**I).astype(int)])
        D=sp.coo_matrix((np.ones(2*len(R)),(np.r_[R,C+len(rows)],np.tile(np.arange(len(R)),2))),(len(rows)+len(cols),len(R))).tocsr()
        b=np.r_[p[rows]/p[rows].sum(),p[cols]/p[cols].sum()]
        z=opt.linprog(-np.ones(len(C)),A_ub=D,b_ub=b,options={'tol':1e-9},method='interior-point')
        if not z.success: print('warning',k,z.message,flush=True)
        if z.fun>-1+1e-6:
            print('fail',n,k,1+z.fun,flush=True);return
    print('pass',n,flush=True)
if __name__=='__main__':
 for box in [(m,) for m in range(2,11)]+[(2,2),(2,3),(2,4),(3,3),(2,2,2)]:
    P=kernel(box)
    X,p=stat(P)
    print('box',box,flush=True)
    matching(X,p)
