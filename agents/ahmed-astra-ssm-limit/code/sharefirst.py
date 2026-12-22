from branchscan import *
def calc(m,k):
    S=profile(k); Q=len(S)
    A,B,w=env(m)
    F=np.zeros((Q,Q,len(w),len(w)),dtype=np.int64)
    V=np.arange(1,m+1)*2
    for h in [0,1]:
        LT=V-S[:,np.minimum(A,k)]-h
        ok=LT.min(2)>0
        X=np.max(B[None,:,:,None]*(LT[:,:,:,None]<=np.arange(2*m+1)),axis=2)*ok[:,:,None]
        for j in range(len(X)):
            for l in range(len(w)):
                if not ok[j,l]:continue
                f=V-X[j,l,A]
                F[j,:,l,:]+=np.clip((f[None,:,:]-S[:,np.minimum(B,k)]).min(2),0,2)
    # second A internal, B external. first B internal
    for l in range(1,m+1):
        r=3**l;v=len(w)//r
        W=env(l)[2].astype(np.int64)
        D=np.einsum('ijpukv,p,k->ijuv',F.reshape(Q,Q,r,v,r,v),W,W)
        C=D*D[0,0]-D[:,0][:,None]*D[0][None,:]
        a,b,i,j=np.unravel_index(C.argmax(),C.shape)
        print(m,k,l,C[a,b,i,j],S[a],S[b],A[i],A[j],flush=True)
if __name__=='__main__':
 for m,k in [(2,4),(3,3),(4,3)]:calc(m,k)
