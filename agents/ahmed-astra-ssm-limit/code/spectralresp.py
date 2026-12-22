from fast_return import *
def spec(P,A):
    X=seq(len(P))
    sig=1-2*X
    G=np.linalg.inv(np.eye(len(P))-P)
    GS=np.linalg.inv(np.eye(len(P))-sig[:,:,None]*P)
    v=np.einsum('sij,sj->si',GS,sig*(1-P.sum(1)))
    F=np.prod(np.where(X,v[:,None,:],1.),axis=-1)
    T=np.ones((len(X),1+len(A)))
    T[:,1:]=1-X[:,A]
    C=np.linalg.solve(F.T,T)
    pi=np.linalg.solve(F,np.eye(1,len(X))[0])
    grad=np.array([np.prod(np.where(X*(np.arange(len(P))!=i),v[:,None,:],1.),axis=-1)@(pi*X[:,i]) for i in range(len(P))]).T
    R=np.einsum('si,sij,sj->sj',grad,GS,sig)
    L=R*(1-v)
    return X,G,v,C,pi,grad,R,L
def check(P,A):
    X,G,v,C,pi,grad,R,L=spec(P,A)
    print('diag',len(P),round(pi.min(),9), np.max(abs(C[:,0][1:])), np.min(abs(v)),flush=True)
    for a,i in enumerate(A):
        c=C[:,a+1]
        U=abs(c*L[:,0])
        W=U@X
        print(i,'act',round(c@L[:,0],7),'abs',round(U.sum(),6),'same',round(W[i],6),'G',round((G[0,i]/G[i,i])**2,6),'w',np.round(W,5),flush=True)
        if a==0: print('wt',np.round((abs(c[:,None]*grad).sum(0)),4),flush=True)
if __name__=='__main__':
 for z in [.75,.99,1-1.e-5]:
    print('ret',z,flush=True)
    for n in range(2,10):
        try:check(kernel([n])*z,[0,n//2,n-1])
        except np.linalg.LinAlgError:pass
