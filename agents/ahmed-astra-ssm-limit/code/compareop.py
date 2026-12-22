from pos import *
def test(P):
 n=len(P);X,p,A,B,_=op(P)
 I=np.eye(len(p))
 for i in range((n+1)//2):
    O=I[X[:,i]==0]+I[X[:,i]==1]
    U=O@(A[i]-I);V=O@(B[i]-I)
    def ratio(x,y):
        h=x@np.linalg.pinv(y)
        return round(np.max(np.real(np.linalg.eigvals(h))),5)
    print(n,i,'L2',ratio((U*p)@U.T,(V*p)@V.T),'energy',ratio(-(U*p)@O.T,-(V*p)@O.T))
if __name__=='__main__':
 for box in [[n] for n in range(2,8)]+[[2,2],[3,2]]:
    try:test(.974*kernel(box))
    except ValueError:pass
