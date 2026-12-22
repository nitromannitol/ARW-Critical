from returns import *
def trace(P,U):
    return np.eye(len(U))-np.linalg.inv(G(P)[np.ix_(U,U)])
def cost(P,S,r):
    return mean(pi(trace(P,S),r)).sum() if S else 0.
def test(T,P,U,r,Q):
    n=len(P); Z=range(n)
    v=[cost(P,[j for j in Z if (m>>j)&1],r) for m in range(1<<n)]
    d=[v[i]+v[j]-v[i|j]-v[i&j] for i in range(1<<n) for j in range(i) if i&j!=j]
    Y=sorted(set(Z)-set(U))
    if Y:
        ma=mean(pi(Q,r)).sum(); mb=mean(pi(restrict(P,Y),r)).sum()
        x=cost(P,U,r);y=cost(P,Y,r)
        print(T,r,'trace overpay',x-ma,y-mb,'signed interaction',x+y-v[-1],'remaining',v[-1]-x-mb,v[-1]-y-ma,'sub range',min(d),max(d),flush=True)
    else:print(T,r,'sub range',min(d or [0]),max(d or [0]),flush=True)
if __name__=='__main__':
    for x in itertools.chain(allcases(),symmetric_edge_cases()):test(*x)
    test('one',np.array([[.5]]),[0],'SSM',np.zeros((1,1)))
    for n in range(2,9):test('p%d'%n,path(n),list(range(n//2)),'SSM',path(n//2))
