from pos import *
def cost(P,wh,printall=False):
 X,p,A,B,R=op(P)
 n=len(P);N=len(p)
 G=np.linalg.inv(np.eye(n)-P)
 H=np.tensordot(wh,A,axes=(0,0))
 F=np.linalg.solve(H.T-np.eye(N)-p[None,:], X-p@X)
 T=(A.transpose(0,2,1)@F-F[None,:,:])/G[:,None,:]
 return -T.min(1),T.max(1),T
if __name__=='__main__':
 for n in range(2,9):
    P=kernel([n])*.9843
    for i in [0,n//2]:
        try:
            L,R,T=cost(P,np.eye(n)[i])
        except Exception:continue
        print(n,i,'neg',np.round(L[:,i],4),'pos',np.round(R[:,i],4),flush=True)
        id=T[:,:,i].min(axis=1)
