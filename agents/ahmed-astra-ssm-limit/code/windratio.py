from cov import *
def compare(L,P,X,p,Y,q,windows):
    G=np.linalg.inv(np.eye(len(P))-P)
    W=L
    if isinstance(W,int):W=np.arange(W)
    Q=P[np.ix_(W,W)]
    F=np.linalg.inv(np.eye(len(W))-Q)
    ratios=[]
    for sites in windows:
        A=np.array(sites)
        new=np.bincount((X[:,W[A]]@(2**np.arange(len(A)))).astype(int),weights=p)
        old=np.bincount((Y[:,A]@(2**np.arange(len(A)))).astype(int),weights=q)
        cost=np.log(np.linalg.det(G[np.ix_(W[A],W[A])])/np.linalg.det(F[np.ix_(A,A)]))
        if cost<1.e-14:continue
        probs=np.log(new/old)/cost
        k=probs.argmax()
        ratios.append((round(probs[k],7),-round(probs.min(),7),sites,int(k),round(cost,7)))
    if ratios: return max(ratios),max(ratios,key=lambda a:a[1])
def line(n):
    Y,q=stat(kernel((1,)))
    for l in range(2,n+1):
        P=kernel((l,))
        X,p=stat(P)
        for k in [1,2,3,4]:
            if k>=l:continue
            W=[list(range(i,i+k)) for i in range(l-k)]
            D=compare(l-1,P,X,p,Y,q,W)
            print('row',l,k,*D,flush=True)
        Y,q=X,p
def boxes(B):
    P=kernel(B)
    X,p=stat(P)
    for i in range(len(P)//2+1):
        W=np.delete(np.arange(len(P)),i)
        Y,q=stat(P[np.ix_(W,W)])
        A=[list(s) for k in (1,2,3,4) for s in itertools.combinations(range(len(W)),k)]
        print('box',B,i,*compare(W,P,X,p,Y,q,A),flush=True)
if __name__=='__main__':
    line(11)
    for box in ([2,4],[3,3],[2,5],[2,2,2]):boxes(box)
