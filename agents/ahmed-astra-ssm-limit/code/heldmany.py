from pos import *
def multi(P,j):
 n=len(P); H,p,A,B,R=op(P)
 idx=np.flatnonzero(np.arange(n)!=j)
 Q=P[idx][:,idx]
 Y,pi,C,_,_=op(Q); U=np.linalg.inv(np.eye(n-1)-Q)
 q=p[H[:,j]==0]+p[H[:,j]==1]
 F=Y@U
 a=U@P[idx,j]; b=P[j,idx]@U
 g=1/(1-P[j,j]-P[j,idx]@a)
 hs=np.array(list(itertools.product([0,1,2],repeat=n-1))[1:])
 z=np.repeat(q[:,None],len(hs),axis=1)
 for v in range(n-1):
    for r in [1,2]:
        ix=hs[:,v]>=r
        z[:,ix]=C[v]@z[:,ix]
 J=(q-z.T)@F
 ref=(hs@a)[:,None]*b*g
 A=np.where(ref>1e-6,J/np.maximum(1e-8,ref),1)
 i,w=np.unravel_index(A.argmin(),A.shape)
 return A[i,w],(j,idx[w],hs[i].tolist(),J[i,w],ref[i,w])
if __name__=='__main__':
 np.random.seed(2491)
 for r in range(3,8):
    P=.993*kernel([r])
    for j in range(0,(r+1)//2):
        try:print(r,multi(P,j),flush=True)
        except ValueError:pass
 for kind in ['bip','mixed','rev','dir']:
    val=0;ps=None
    for i in range(2000):
        n=np.random.randint(3,7)
        P=np.random.random((n,n))**2
        if kind=='bip':P*=np.indices(P.shape).sum(0)%2
        np.fill_diagonal(P,0)
        if kind!='dir':P+=P.T.copy()
        if kind=='rev' or kind=='dir':
            P*=.991/(P.sum(1)+np.random.random(n)**4)[:,None]
        else:P*=.991/P.sum(1).max()
        try:a,w=multi(P,0)
        except ValueError:continue
        if a<val:val=a;ps=(w,P.tolist())
    print(kind,val,ps,flush=True)
