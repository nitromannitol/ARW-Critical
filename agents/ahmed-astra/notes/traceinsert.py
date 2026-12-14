from lower_check import *
def tail_kern(g):
    # H(x) = M_x[exitrow_x I+P_x H], solve column blocks
    n=g.n
    MM=np.array([M(g,x) for x in range(n)])
    K=(MM[:,None,:,:]*g.P[:,:,None,None]).transpose(0,2,1,3).reshape(n*g.N,-1)
    C=(MM*g.exit[:,None,None]).reshape(n*g.N,-1)
    return np.linalg.solve(np.eye(n*g.N)-K,C).reshape(n,g.N,-1)
def test(g,i):
    p=fold(g.pi,i,1)
    q=fold(g.pi,i,0)
    T=g.remove(i)
    B=np.delete(g.P[i,:],i)
    Z=np.einsum('i,ijk->jk',B,tail_kern(T))+g.exit[i]*np.eye(T.N)
    P=p@Z
    assert max(abs(T.pi@Z-T.pi))<1e-6
    u=np.arange(T.N);bits=u[:,None]>>np.arange(T.n)&1
    n=bits.sum(axis=1)
    k=np.bincount(n,weights=T.pi)
    d=np.bincount(n,weights=P)/k
    assert max(abs(np.bincount(n,weights=q)+np.r_[0,np.bincount(n,weights=p)[:-1]]-k+np.bincount(n,weights=P)-np.r_[0,np.bincount(n,weights=P)[:-1]]))<1e-6
    return T.qs(P).min(),(P@bits-P.sum()*(T.pi@bits)).max(),max(np.diff(d)),np.cov(d,k)[0,1]
if __name__=='__main__':
 np.random.seed(411)
 for n in range(2,8):
    g=line(n)
    vals=np.array([test(g,i) for i in range(n)])
    print(n,'lines',vals.min(0),vals.max(0),flush=True)
    if n<=6:
        vals=np.array([test(rand(n,np.exp(np.random.uniform(-1,1,n)),k%2),0) for k in range(40)])
        print(n,'random',vals.min(0),vals.max(0),flush=True)

