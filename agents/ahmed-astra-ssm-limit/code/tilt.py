from pos import *
def inverse(P):
    n=len(P);H,pi,A,B,R=op(P);N=len(pi)
    K=np.ones((N,N))
    K[0]=0;K[0,-1]=1
    for i in range(n):
        k=2**i
        K[k:2*k]=K[:k]@A[n-i-1]
    U=np.linalg.inv(K[:,::-1].T)
    Y=H.sum(1)
    print('n',n,'K',np.min(K),'diag',np.diag(K[:,::-1]).min(),'U',U.min(),'err',np.max(abs(U@np.ones(N)-pi/pi[-1])))
    if n<4: print('U',np.round(U,3),np.round(U@(np.arange(n+1)==Y[:,None]),3))
    for t in (.0001,.2,.6,.9,.99):
        z=U@t**Y
        print('t',t,z.min(),(z/t**Y).min(),(z/t**Y).max(),flush=True)
if __name__=='__main__':
 for n in range(2,10):
    try:inverse(.99912*kernel([n]))
    except ValueError:pass
