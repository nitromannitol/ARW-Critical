from trace_screen import *
def trans(P,h):
    return P*h[None,:]/h[:,None]
def calc(P,i,d=30):
    n=len(P); S=seq(n)
    z=np.exp(2j*np.pi*(np.arange(d)+0.35)/d)*.86
    k=1-P.sum(1); w=stationary(P)
    G=np.linalg.inv(np.eye(n)-P)
    L=G[:,i]*k[i]
    T=np.array([1+(x-1)*L for x in z])
    def extend(h):
        K=trans(P,h)
        y=1-2*S
        v=np.linalg.solve(np.eye(n)-y[:,:,None]*K,y*(1-K.sum(1)))
        F=np.prod(np.where(S[None,:,:],v[:,None,:],1.),axis=-1)
        pp=np.linalg.solve(F,np.eye(1,len(S))[0])
        return pp/w*np.prod(np.where(1-S,h[None,:],1.),axis=-1)
    val=np.array([extend(h) for h in T])
    C=np.fft.fft(val,axis=0)/d/z[0]**np.arange(d)[:,None]
    if abs(C.imag).max()>1.e-6:raise ValueError('inaccurate')
    D=C.real
    return S,D,L
if __name__=='__main__':
 for n in range(2,8):
    S,D,L=calc(kernel([n])*.997,0)
    print(n,np.min(D),np.max(abs(D*(np.arange(len(D))[:,None]>n-S.sum(1)))),L)
    sel=np.min(D,axis=0)<-1e-7
    if n<=4:sel[:]=True
    print(np.hstack((1-S[sel],np.round(D[:n+1,sel].T,6)))[:10])
