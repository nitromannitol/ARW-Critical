from sand_curvature import *
from scipy.optimize import linprog

def chains(n):
    old=[[] for _ in range(1<<n)]
    out=[]
    for i in range(1,1<<n):
        a=[[i]]
        for j in range(1,i):
            if j&i==j:a.extend(c+[i] for c in old[j])
        old[i]=a
        out.extend(a)
    return out
def price(P):
    m=Curvature(P)
    n=m.n
    a=m.Q@(np.eye(n)-P).T
    x=a.sum(axis=1)
    l=chains(n)
    B=np.zeros((2**n,len(l)))
    for k,L in enumerate(l):
        y=x[L]
        B[L,k]=1/np.prod(y[:,None]-y[None,:]+np.eye(len(y)),axis=0)
    B=B[1:]
    return a,x,m.coef,B
def solve(P,z,xp=0):
    a,x,c,B=price(P)
    y=(c[1:,xp]*(a[1:]@z)**2)
    Y=B/np.maximum(np.max(abs(B),axis=0),1.e-8)
    q=linprog(y,-Y.T,np.zeros(Y.shape[1]),bounds=(0,1))
    if not q.success:raise RuntimeError
    return q.fun,q.x,y
def test(P,tot=100):
    n=len(P)
    rng=np.random.default_rng(120)
    w=None
    for _ in range(tot):
        z=rng.normal(size=n)
        j=rng.integers(n)
        v=solve(P,z,j)
        if w is None or v[0]<w[0][0]:w=v,z,j
    return w
def regnet(n,seed,t=.85):
    rng=np.random.default_rng(seed)
    x=np.tril(rng.exponential(size=(n,n)))**1.2
    P=x+x.T
    for _ in range(180):
        h=P.sum(axis=1)**-.5
        P=P*h*h[:,None]
    return t*P

def matrixdual(P,xp,attempts=160):
    n=len(P);a,x,c,B=price(P)
    tr=np.triu_indices(n)
    C=np.einsum('si,sj,s->sij',a[1:],a[1:],c[1:,xp])
    B=B/np.maximum(np.max(abs(B),axis=0),1.e-8)
    ii,jj=tr
    v=1+(ii!=jj)*1.
    d=len(v)
    rng=np.random.default_rng(1323)
    tests=np.eye(n)
    G=C[:,ii,jj]*v
    UU=[]
    X=None
    for i in range(attempts):
        if i==0:
            bidx=np.tile(np.arange(B.shape[1]),n)
            vs=np.repeat(tests,B.shape[1],axis=0)
        else:
            h=np.einsum('st,sij->tij',B,X)
            e,Q=np.linalg.eigh(h)
            if e.min()>-5e-7:return q.fun,e.min(),X
            bidx,vidx=np.where(e<-5e-7)
            vs=Q[bidx,:,vidx]
        UU.append(np.einsum('ks,kd->ksd',B[:,bidx].T,v*vs[:,ii]*vs[:,jj]).reshape(len(vs),-1))
        z=np.concatenate(UU)
        opt=linprog(G.ravel(),-z,np.zeros(len(z)),bounds=(-1,1))
        if not opt.success:return 'fail',opt.message,i
        q=opt
        if q.fun>=-1e-7:return 'ok',q.fun,i
        X=np.zeros_like(C)
        X[:,ii,jj]=X[:,jj,ii]=q.x.reshape(-1,d)
    return 'unfinished',q.fun,X


def matrixsdp(P,xp=0,end=True,simple=False,basis='a',norm=False):
    import scipy.sparse as sp
    import clarabel as cl
    n=len(P);a,x,c,B=price(P)
    if end:
       L=chains(n)
       pick=np.array([l[-1]+1==2**n and (not simple or len(l)+l[0].bit_count()-1==n) for l in L])
       B=B[:,pick]
    if basis=='q':a=a@np.linalg.inv(np.eye(n)-P)
    ne=2**n-1
    r,j=np.triu_indices(n)
    idx=np.lexsort((r,j)); r,j=r[idx],j[idx]
    C=np.einsum('si,sj,s->sij',a[1:],a[1:],c[1:,xp])
    if norm:
        R=C.sum(axis=0)
        W=np.linalg.inv(np.linalg.cholesky(R))
        C=W@C@W.T
    B=B/np.maximum(np.max(abs(B),axis=0),1.e-18)
    d=len(r)
    v=np.sqrt(1+(r!=j).astype(float))
    grad=(C[:,r,j]*v).ravel()
    cone=[cl.ZeroConeT(1)]+[cl.PSDTriangleConeT(n) for _ in range(B.shape[1])]
    obj=sp.csc_matrix((ne*d,ne*d))
    M=sp.kron(-sp.csc_matrix(B.T),sp.eye(d),format='csc')
    e=np.zeros((ne,d));e[:,r==j]=1
    M=sp.vstack((sp.csc_matrix([e.ravel()]),M)).tocsc()
    b=np.zeros(M.shape[0]);b[0]=1
    s=cl.DefaultSettings()
    s.verbose=False
    s.max_iter=80
    solver=cl.DefaultSolver(obj,grad,M,b,cone,s)
    sol=solver.solve()
    X=np.zeros_like(C)
    X[:,r,j]=X[:,j,r]=np.array(sol.x).reshape(-1,d)/v[None,:]
    ok=np.linalg.eigvalsh(np.einsum('si,sjk->ijk',B,X)).min()
    return sol.obj_val,ok,str(sol.status),X

def coefficients(P,t):
    from scipy.sparse.linalg import expm_multiply
    from scipy import sparse
    H=np.linalg.inv(np.eye(len(P))-P)-np.eye(len(P))*.5
    b=np.arange(1<<len(P))[:,None]>>np.arange(len(P))&1
    a=np.linalg.solve(H[None,:,:]*b[:,:,None]+np.eye(len(P))[None,:,:]*(1-b[:,:,None]),b[:,:,None])[:,:,0]
    i,j=np.where(b)
    Q=sparse.coo_matrix((a[i,j],(i,i-(1<<j))),shape=(len(a),len(a)))-sparse.diags(a.sum(axis=1))
    z=np.zeros(len(a));z[-1]=1
    return expm_multiply((Q.T*t/(1-P[0].sum())).tocsr(),z)[::-1]
