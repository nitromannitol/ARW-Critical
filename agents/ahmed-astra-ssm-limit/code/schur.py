from lambda_impl import *
from fast_return import seq
def calc(P,z):
 n=len(P)
 X=seq(n)
 s=np.broadcast_to(z,(n,))
 D=1-(1-s)*X
 k=1-P.sum(1)
 H=np.linalg.solve(np.eye(n)-D[:,:,None]*P,D*k)
 K=(H@P.T+k)*(1-2*X)
 F=np.prod(np.where(X[None,:,:],K[:,None,:],1),axis=2)
 pi=np.linalg.solve(F,np.eye(1,2**n)[0])
 return pi@(1-X),pi,pi@((1-X[:,0])*(1-X[:,1]))
if __name__=='__main__':
 np.random.seed(13132)
 for n in range(2,9):
    best=np.zeros(4)
    bestZ=None
    for it in range({2:5000,3:3500,4:2000,5:1500,6:800,7:400,8:150}[n]):
        z=np.exp(2j*np.pi*np.random.rand(n))
        vals,p,p2=calc(kernel([n]),z)
        w=np.array([max(abs(2*vals)),max(abs(1-2*vals)),max(abs(1-4*vals)),abs(4*p2)])
        if w[0]>best[0]:bestZ=(vals,z)
        best=np.maximum(best,w)
    print(n,best,flush=True)
    if best[0]>1.01:print(bestZ,flush=True)
