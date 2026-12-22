from pos import *
def test(P):
 n=len(P);X,pi,A,B,_=op(P);N=len(pi)
 vals=[]
 for i in range(n):
    V=np.eye(N)[X[:,i]==0]+np.eye(N)[X[:,i]==1]
    M=V@((B[i]-A[i])*pi)@V.T
    Z=V@((np.eye(N)-B[i])*pi)@V.T
    v=np.linalg.eigvalsh(.5*(M+M.T))
    H=V@X/2
    H[:,i]=0
    v2=np.linalg.eigvalsh(.5*(H.T@(M+M.T)@H))
    vals.append([v.min(),v.max(),v2.min(),v2.max()])
 print(n,np.round(vals,7),flush=True)
if __name__=='__main__':
 for box in [[i] for i in range(2,9)]+[[2,2],[2,3],[2,4],[2,2,2]]:
    try:test(.9885*kernel(box))
    except ValueError: pass
