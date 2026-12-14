from finite import *
def power_chain(G,b):
    return np.stack([G.add(d,np.r_[b,0]) for d in G.D])
def traps(G,b):
    H=np.linalg.inv(np.eye(G.n)-G.P)
    values=[]; probs=[]
    for mask in range(G.N):
        ix=np.where(mask>>np.arange(G.n)&1)[0]
        T=H[np.ix_(ix,ix)]
        ht=b@H[:,ix]@np.linalg.solve(T,np.ones(len(ix)))
        probs.append(G.c[ix].prod()/np.linalg.det(T))
        values.append(1-ht)
    return np.array(values),np.array(probs)
def check(G,b,t):
    P=power_chain(G,b)
    a,W=traps(G,b)
    assert abs(W.sum()*G.pi[-1]-1)<1.e-7
    for j in range(1,8):
        assert abs((a**j@W)/W.sum()-np.linalg.matrix_power(P,j)[-1,-1])<1.e-7
    X=Graph(G.P+t*np.outer(G.exit,b),G.c)
    assert abs(X.pi[-1]-(1/((1-t)/(1-t*a)@W)))<1.e-7
    assert max(X.pi*(1-t)-G.pi)<1.e-7
    N=np.array([m.bit_count() for m in range(G.N)])
    # stationary joint law at 0 of the state and reflected maximum
    n=G.n; J=G.pi[:,None]*(N[:,None]==np.arange(n+1))
    ker=np.zeros((n+1,n+1))
    for i in range(n+1):
        for j in range(1,i+1):ker[i,j]=t*(1-t)**(i-j)
        ker[i,0]=(1-t)**i
    for _ in range(10000):
        Y=P.T@J@ker
        for i in range(n+1):
            d=N==i
            Y[d,i]=Y[d,:i+1].sum(1)
            Y[d,:i]=0.
        if (np.abs(Y-J)).sum()<1.e-12:break
        J=Y
    assert abs(Y.sum(0)-np.bincount(N,weights=X.pi)).max()<1.e-7
    assert abs(np.bincount(N,weights=G.pi)@np.arange(G.n+1)-G.pi@N)<1e-8
    return P
if __name__=='__main__':
    np.random.seed(411)
    for n in range(2,7):
        for G in [line(n)]+[rand(n,np.exp(np.random.uniform(-1,1,n))) for _ in range(12)]:
            for t in (.25,.75,.99):
                check(G,np.random.dirichlet(np.ones(n)),t)
    print("ok")

