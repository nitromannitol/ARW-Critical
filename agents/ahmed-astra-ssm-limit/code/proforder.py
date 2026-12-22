from branchscan import *
def collect(k):
    S=profile(k)
    C=[]
    M={tuple(t):i for i,t in enumerate(S)}
    for i,t in enumerate(S):
        for j in range(1,k+1):
            z=t.copy();z[j]+=1
            if tuple(z) in M: C.append((i,M[tuple(z)]))
    return S,np.array(C,dtype=int)
def calc(k,two=False):
    S,C=collect(k)
    A,B,w=env(k)
    F=[]
    for t in S:
        if two:F.append(step(t,S,k));continue
        z=2*np.arange(1,k+1)-t[np.minimum(A,k)]
        h=np.clip((z[None,:,:]-S[:,np.minimum(B,k)]).min(2),0,2)
        F.append(h@w)
    F=np.array(F)
    L=C[:,0];H=C[:,1]
    U=F[np.ix_(L,L)]*F[np.ix_(H,H)]-F[np.ix_(L,H)]*F[np.ix_(H,L)]
    i,j=np.unravel_index(U.argmax(),U.shape)
    print('pair' if two else 'one',k,len(S),(U>0).sum(),U[i,j],S[C[i]],S[C[j]],F[np.ix_(C[i],C[j])],flush=True)
    G=np.zeros((len(S),2*k,2*k))
    D=np.zeros(len(S))
    for i,t in enumerate(S):
        for r,v in transfer(t,k):
            G[i]+=v*(r[1:,None]>=np.arange(1,2*k+1))
            D[i]+=v
    G/=np.maximum(1,D[:,None,None])
    V=G[L]-G[H]
    V[D[H]==0]=-2
    i,j,m=np.unravel_index(V.argmax(),V.shape)
    print('st',k,(V>1e-9).sum(),V[i,j,m],S[C[i]],j+1,m+1,G[C[i],j,m],flush=True)
if __name__=='__main__':
 for k in (2,3,4,5):calc(k)
 for k in (2,3):calc(k,True)
