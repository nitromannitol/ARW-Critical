from trace_screen import *
def calc(P,W,d=80,r=.7):
 n=len(P); S=seq(n)
 Z=np.exp(2j*np.pi*(np.arange(d)+0.35)/d)*r
 T=np.delete(np.arange(n),W)
 obs=np.prod(S[:,W],axis=1)
 def one(x):
    K=x*P
    y=1-2*S
    v=np.linalg.solve(np.eye(n)-y[:,:,None]*K,y*(1-K.sum(1)))
    F=np.prod(np.where(S[None,:,:],v[:,None,:],1.),axis=-1)
    p=np.linalg.solve(F,np.eye(1,len(S))[0])@obs
    g=np.linalg.inv(np.eye(n)-K)
    a=1/np.linalg.det(g[np.ix_(W,W)])
    return [1-(2**len(W))*p*a, g[np.ix_(W,W)].sum()-2*p if len(W)==1 else 0]
 M=np.array([one(x) for x in Z])
 C=np.fft.fft(M,axis=0)/d/Z[0]**np.arange(d)[:,None]
 return C.real[1:18],np.max(abs(C.imag[:18]))
if __name__=='__main__':
 for box in ([2],[3],[4],[5],[6],[7],[8],[2,2],[2,3],[2,2,2]):
    P=kernel(box)
    for W in ([0],[len(P)//2],[0,1]):
        A,err=calc(P,W)
        print(box,W,err,np.round(A.min(0),8),flush=True)
        print('sum',A.sum(0),'weak',np.round(A[:,0],6),flush=True)
        if A[:,1].min()<-1.e-6:print('excess',np.round(A[:,1],6))
