from cov import *
def full_S(P):
    from pos import op
    X,p,A,B,R=op(P)
    n=len(P);m=len(p)
    S=1-2*X
    mat=np.eye(n)-S[:,:,None]*P
    # transform under applying S matrix to evaluations at sign variables?
    # vv^eta -> sigma^height weighted by det, since sigma^(eta+arrivals) independent of emission counts.
    root=np.linalg.solve(mat,S*(1-P.sum(1)))
    F=np.prod(np.where(X[None,:,:],root[:,None,:],1.),axis=-1)
    C=np.prod(np.where(X[None,:,:],S[:,None,:],1.),axis=-1)
    return X,p,F,C,np.linalg.det(mat)
if __name__=='__main__':
 P=kernel([2])
 X,p,F,C,d=full_S(P)
 print(X,p,F,C,d)
 print('guess',(F.T/d)@np.linalg.inv(C.T))
