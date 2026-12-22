from sym import *
import itertools
def ratio(P,j=-1):
    n=len(P)-1
    idx=np.delete(np.arange(n+1),j)
    small=P[np.ix_(idx,idx)]
    p=sorted_stat(P).reshape((2,)*(n+1)).sum(j)
    q=sorted_stat(small).reshape((2,)*n)
    g=np.linalg.inv(np.eye(n+1)-P)[j,j]
    ret=np.zeros((n,2))
    for k in range(1,n+1):
        for D in itertools.combinations(range(n),k):
            A=tuple(a for a in range(n) if a not in D)
            I=list(idx[list(A)])+[j]
            r=g/np.linalg.inv(np.eye(n+1-k)-P[np.ix_(I,I)])[-1,-1]-1
            if r<1.e-9:continue
            x=(p.sum(A)/q.sum(A)-1)/r
            if q.sum(A).min()<1.e-9:continue
            if x.max()>2 and ((p.sum(A)-q.sum(A)*(r+1)).max()>1e-8):
                print('big',j,D,x.max(),P.tolist(),flush=True)
                return None
            ret[k-1]=[min(ret[k-1,0],x.min()),max(ret[k-1,1],x.max())]
    return ret
if __name__=='__main__':
    for box in [[n] for n in range(2,11)]+[[2,4],[3,3],[2,2,2]]:
        print(box,ratio(kernel(box)),flush=True)
    np.random.seed(10)
    for n in range(3,8):
        best=np.zeros((n-1,2))
        for i in range(2000):
            P=sym(n,scale=np.random.uniform(.1,3),path=bool(i%2))
            x=ratio(P,np.random.randint(n))
            if x is None:break
            best[:,0]=np.minimum(best[:,0],x[:,0]);best[:,1]=np.maximum(best[:,1],x[:,1])
        print('best',n,best,flush=True)
