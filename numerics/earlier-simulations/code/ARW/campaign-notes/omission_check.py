from finite import *
def compare(g):
    n=g.n
    G=np.linalg.inv(np.eye(n)-g.P)
    masksT=((np.arange(g.N)[:,None]>>np.arange(n))&1)
    M=np.eye(n)-g.P[None,:,:]*(1-masksT[:,None,:])
    H=np.linalg.inv(M)@g.exit
    q=masksT*H
    z=(1-masksT)*H
    D=np.linalg.det(M)
    w=np.prod(g.c**masksT,axis=1)/D
    w/=w.sum()
    B=np.diag((w@masksT)/g.c)
    for t in range(g.N):
        for j in np.nonzero(masksT[t])[0]:
            u=t^(1<<int(j))
            # The walk matrix forbids future arrivals in T minus j
            L=np.linalg.inv(M[u])[:,j].copy()
            L[j]=0
            B[j]-=w[t]/g.c[j]*masksT[t]*L
    d=np.linalg.inv(B)
    beta=d.diagonal()/G.diagonal()
    F=1+((w@q)-q)@d
    assert F.min()>-1e-10
    low=(masksT.T@(w[:,None]*masksT))/(w@masksT)[None,:]
    assert (d.T-beta[:,None]*G*low).min()>-1e-9
    assert (d.T-beta[:,None]*G).max()<1e-9
    assert np.max(np.abs(F[1<<np.arange(n),np.arange(n)]-F.min(axis=0)))<1e-9
    A=np.array([np.array([g.add(o,i) for o in g.D]) for i in range(n)])
    # Generate the original signed components using the addition kernels.
    C=np.zeros((g.N,g.N))
    C[:,0]=1
    for i in range(n):
        ix=masksT[:,i]==1
        C[ix]=g.c[i]*(C[ix]@(A[i]-np.einsum('j,jkl->kl',g.P[i],A)-g.exit[i]*np.eye(g.N)))
        C[~ix]=C[~ix]@A[i]
    val=C[:,-1,None]+C[:,g.N-1-(1<<np.arange(n))]
    errs=[np.max(np.abs(C[:,-1]-w)),np.max(abs(val-w[:,None]*F))]
    if g.exit.min()>0:
        Y=((1-masksT)-masksT/g.c)/H
        errs.append(np.max(abs(B+Y.T@(w[:,None]*q))))
    return max(errs)
if __name__=='__main__':
    np.random.seed(600)
    lens=[]
    for n in range(1,7):
        lens.append(compare(line(n)))
        for t in range(40):
            g=rand(n,np.exp(np.random.uniform(-1,1,n)),t%2)
            g=Graph(.90*g.P+.05*np.eye(n),g.c)
            lens.append(compare(g))
    print('networks',len(lens),'maximum error',max(lens))

