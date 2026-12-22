"""Check the joint record transition by actual simulation of a simultaneous
storage removal, routing cut and signed demand. Compare with independently
computed retained-label and output-state masses, failure included."""
from test import *
from trace import trace
from scipy.optimize import linprog
from scipy.linalg import qr
import flow,random,math,collections
from bisect import bisect_right
from itertools import product
random.seed(503923)
def chooser(slices,T,v,mu,s):
    m,n=slices.shape
    if m==2:
        a=np.zeros((2,2,n))
        a[0,0]=slices[0];a[1,1]=mu[1]*v;a[1,0]=slices[1]-a[1,1]
    else:
        a=np.zeros((m,m,n));idx=[(i,j) for i in range(m) for j in range(i+1)]
        M=np.zeros((2*m*n,n*len(idx)))
        for u,(i,j) in enumerate(idx):
            M[i*n:(i+1)*n,u*n:(u+1)*n]=np.eye(n)
            M[(m+j)*n:(m+j+1)*n,u*n:(u+1)*n]=np.linalg.matrix_power(T,i-j).T
        b=np.r_[slices.ravel(),np.outer(mu,v).ravel()]
        _,r,ii=qr(M.T,pivoting=True);ii=ii[:sum(abs(np.diag(r))>1.e-12)]
        res=linprog(np.zeros(M.shape[1]),A_eq=M[ii],b_eq=b[ii],method='revised simplex',options={'tol':1e-11})
        assert res.success
        for u,(i,j) in enumerate(idx):a[i,j]=res.x[u*n:(u+1)*n]
    return np.cumsum(np.maximum(a,0),axis=1)/np.maximum(slices[:,None,:],1e-20)
def solve(p,Q,x,target,k,N):
    n=len(p);S=[i for i in range(n) if i!=x];m=k or 2
    large=law(p,k);states=list(large);cp=np.cumsum(list(large.values()))
    ref=law(trace(Q,S),k) if S else {():1.}
    g=G(Q);h=g[:,target]/g[target,target]
    expected={}
    for s,w in ref.items():
        for a in range(m):
            y=s[:x]+(a,)+s[x:]
            expected[y]=w/m*(1-np.prod((1-h)**y))
    expected[None]=max(0.,1.-sum(expected.values()))
    if S:
        tr=law(trace(p,S),k)
        flow.check=chooser
        dec=flow.flow(p,k,x)
        inds={s:i for i,s in enumerate(tr)}
    prob=np.cumsum(p,axis=1).tolist()
    prop=np.divide(Q,p,out=np.ones_like(Q),where=p>0).tolist()
    rand=random.random
    result=collections.Counter()
    for _ in range(N):
        z=list(states[min(len(states)-1,bisect_right(cp,rand()))])
        if S:
            col=inds[tuple(z[:x]+z[x+1:])]
            r=min(z[x],bisect_right(dec[z[x],:,col],rand()))
        else:r=z[x]
        L=[[] for _ in range(n)]
        for i in range(n):
            for _ in range(z[i]):
                j=i
                while j<n:
                    d=bisect_right(prob[j],rand())
                    L[j].append(d);j=d
            # Independent balanced loops with least vertex i.
            j=i;path=[]
            while i<=j<n:
                d=bisect_right(prob[j],rand())
                path.append((j,d));j=d
                if j==i:
                    for a,b in path:L[a].append(b)
                    path=[]
        pending=[target]
        for i,row in enumerate(L):
            random.shuffle(row)
            for pos,j in enumerate(row):
                if j<n and prop[i][j]<1 and rand()>=prop[i][j]:
                    row[pos]=n;pending.append(j)
        d=z[x]-r;z[x]=r;i=x
        while True:
            if d>len(L[i]):
                result[None]+=1;break
            for _ in range(d):
                j=L[i].pop()
                if j<n:pending.append(j)
            if not pending:
                result[tuple(z)]+=1;break
            i=pending.pop()
            if i==x:d=1
            else:
                b=(z[i]+1)%k if k else int(rand()<.5)
                d=z[i]+1-b;z[i]=b
    assert all(w in expected for w in result)
    def err(y):
        a=max(0.,min(1.,expected[y]))
        return abs(a-result[y]/N)
    worst=max(err(y) for y in expected)
    score=max(err(y)/(math.sqrt(max(0.,v*(1-v)/N))+1./N) for y,v in expected.items())
    print('failure obs/ref %.6g %.6g max cell abs %.5g standardized %.4g'%(result[None]/N,expected[None],worst,score))
    assert score<6
for name,p,S,k,t in list(tests())+[('one',np.zeros((1,1)),[0],2,np.zeros((1,1)))]:
    print(name,end=' ')
    q=p.copy();q[S]=0;q[np.ix_(S,S)]=pair(p,S,t)
    x=len(p)-1 if t is not None else next(i for i in range(len(p)) if i not in S)
    solve(p,q,x,S[0],k,5000)
