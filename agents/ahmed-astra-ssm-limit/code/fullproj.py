from pos import *
def simulate(P):
    n=len(P);H,pi,A,B,R=op(P);N=len(pi)
    K=np.ones((N,N))
    K[0]=0;K[0,-1]=1
    for i in range(n):
        k=2**i
        K[k:2*k]=K[:k]@A[n-i-1]
    Qs,pi=Q(P)
    M=np.eye(N)-K@Qs@np.linalg.inv(K)
    KK=np.eye(N)
    for i in range(n):KK-=0
    print(n,'K',K.min(),'M',M.min(), 'L1', np.abs(M).sum(2).max(),'res',np.max(abs(M.sum(2)-1)))
    if n<4:print(np.round(M[0],4))
    return H,K,M
if __name__=='__main__':
 for n in range(2,9):
    try:simulate(.93456*kernel([n]))
    except ValueError:pass
