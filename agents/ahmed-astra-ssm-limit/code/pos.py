from pathproj import *
def op(P):
    n=len(P)
    H=np.array(list(itertools.product([0,1],repeat=n)))
    m=len(H)
    s=1-2*H
    root=np.linalg.solve(np.eye(n)-s[:,:,None]*P,s*(1-P.sum(1)))
    F=np.prod(np.where(H[None,:,:],root[:,None,:],1.),axis=-1)
    if np.linalg.cond(F)>1e9:raise ValueError('sing')
    L=np.linalg.inv(F)
    A=L@(root.T[:,:,None]*F)
    B=np.einsum('ij,jab->iab',P,A)+(1-P.sum(axis=1))[:,None,None]*np.eye(m)
    R=np.zeros_like(B)
    for j in range(n):
        R[j][:,H[:,j]==1]=(B[j]+np.eye(m))[:,H[:,j]==0]
    return H,L[:,0],A,B,R
def paths(P):
    H,p,A,B,R=op(P)
    n,m=len(P),len(H)
    mat=(R[:,None,:,:]*P[:,:,None,None]).transpose(1,2,0,3).reshape(n*m,n*m)
    src=(p[:,None]*np.eye(n)[:,None,:]).reshape(n*m,n)
    W=np.linalg.solve(np.eye(n*m)-mat,src).reshape(n,m,n)
    print('error',np.max(abs(W.sum(axis=1)-np.linalg.inv(np.eye(n)-P).T)))
    U=np.empty((n,n))
    for j in range(n):
        v=W[j][H[:,j]==0]-W[j][H[:,j]==1]
        U[j]=np.abs(v).sum(axis=0)
        if n<4:print(j,'flux',np.round(v.T,6))
    print('flux',np.round(U,5))
if __name__=='__main__':
    for n in (2,3,4,5,6):
        try:paths(.99*kernel([n]))
        except ValueError as ex:print(str(ex))
