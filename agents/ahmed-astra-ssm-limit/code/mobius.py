from cov import *
from lor_scan import *
def row(P,x):
    n=len(P)
    L=np.linalg.slogdet(np.eye(n)-P)[1]
    X,p=stat(P)
    val=p@X[:,x] if isinstance(x,int) else p@np.prod(1-X[:,x],axis=1)
    return [L,val,L+np.log(val),L+np.log1p(-val)]
def line():
    LL={}
    for n in range(1,12):
        P=kernel([n])
        X,p=stat(P)
        L=np.log(n+1)-n*np.log(2)
        vals=p@X
        for x in range(n):LL[(x,n-1-x)]=np.array([L,vals[x],L+np.log(vals[x]),L+np.log1p(-vals[x])])
        if n>=3:
            print('line',n,flush=True)
            for x in range(n//2+1):
                a,b=x,n-1-x
                delta=LL[a,b]-LL.get((a-1,b),np.array([np.log(n)-(n-1)*np.log(2),0.,np.log(n)-(n-1)*np.log(2),np.log(n)-(n-1)*np.log(2)]))-LL[a,b-1]+LL.get((a-1,b-1),np.array([np.log(n-1)-(n-2)*np.log(2),0.,np.log(n-1)-(n-2)*np.log(2),np.log(n-1)-(n-2)*np.log(2)]))
                print(a,b,np.round(delta[1:]/delta[0],5),flush=True)
def mob(P):
    n=len(P)
    M=np.zeros((2**n,n,4))
    for i,S in enumerate(seq(n)):
        if i==0:continue
        A=np.flatnonzero(S)
        Q=P[np.ix_(A,A)]
        X,p=stat(Q)
        L=np.linalg.slogdet(np.eye(len(A))-Q)[1]
        v=p@X
        M[i,:,0]=M[i,:,2]=M[i,:,3]=L
        M[i,A,1]=v
        M[i,A,2]+=np.log(v)
        M[i,A,3]+=np.log1p(-v)
    for j in range(n):
        I=np.flatnonzero(np.arange(2**n)&(1<<j))
        M[I]-=M[I^(1<<j)]
    sel=M[:,:,0]<-1.e-11
    a=M[sel][:,1:]/M[sel][:,:1]
    print('minmax',np.round(a.min(0),7),np.round(a.max(0),7),flush=True)
    return M
if __name__=='__main__':
    line()
    for box in ([2,3],[2,4],[2,2,2],[3,3]):
        print('box',box,flush=True)
        M=mob(kernel(box))
