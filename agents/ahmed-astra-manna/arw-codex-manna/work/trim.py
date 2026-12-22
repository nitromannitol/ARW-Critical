"""Joint tag / residual state / lengths test. LP and loop sampler adapted from x1/work/combined.py."""
from multires import *
from scipy.optimize import linprog
from scipy.linalg import qr
from bisect import bisect_right
import random,collections
random.seed(424572)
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
def run(name,P,U,r,A,N=15000):
    n=len(P); m=3 if r=='thr3' else 2
    x=next((i for i in range(n) if i not in U),n-1)
    S=[i for i in range(n) if i!=x]
    Q=P.copy();Q[U]=0;Q[np.ix_(U,U)]=A
    d=pi(P,r);zlist=list(d);cp=np.cumsum(list(d.values()))
    def small(P):return pi(trace(P,S),r) if S else {():1.}
    ref=small(Q);base=small(P)
    idx={z:i for i,z in enumerate(base)}
    sl=np.zeros((m,len(idx)))
    for z,w in d.items():sl[z[x],idx[z[:x]+z[x+1:]]]=w
    T=None
    if m==3:
        T=np.eye(len(idx))*(1-P[x].sum())/(1-P[x,x])
        for z,i in idx.items():
            for l,j in enumerate(S):
                h=list(z);h[l]+=1
                for y,p in lib.stab(trace(P,S),lib.chain([[0,1,0],[0,0,1],[1,0,0]]),h).items():
                    T[i,idx[y]]+=P[x,j]/(1-P[x,x])*p
    choice=chooser(sl,T,np.array(list(base.values())),np.ones(m)/m,None)
    t=.91
    c=np.linalg.det(np.eye(n)-Q)/np.linalg.det(np.eye(n)-t*Q)
    g=t*G(t*Q)@(1-Q.sum(1))
    expected={}
    for z,w in ref.items():
        e=c*np.prod(g[S]**np.asarray(z))
        for l in range(m):
            expected[l,z,1]=w/m*e;expected[l,z,0]=w/m*(1-e)
    p=np.cumsum(P,axis=1).tolist()
    b=np.divide(Q,P,out=np.ones_like(P),where=P>0).tolist()
    rand=random.random;cnt=collections.Counter()
    for rep in range(N):
        z=list(zlist[bisect_right(cp,rand())])
        k=idx[tuple(z[:x]+z[x+1:])]
        l=min(z[x],bisect_right(choice[z[x],:,k],rand()))
        L=[[] for i in range(n)]
        for i in range(n):
            for _ in range(z[i]):
                j=i
                while j<n:
                    u=bisect_right(p[j],rand());L[j].append(u);j=u
            j=i;path=[]
            while i<=j<n:
                u=bisect_right(p[j],rand());path.append((j,u));j=u
                if j==i:
                    for a,u in path:L[a].append(u)
                    path=[]
            # Shuffle after all lists generated
        for row in L:random.shuffle(row)
        for _ in range(l):
            j=x
            while j<n:j=L[j].pop()
        stack=[x]*(z[x]-l);z[x]=0
        for i,row in enumerate(L):
            for a,j in enumerate(row):
                if j<n and b[i][j]<1 and rand()>=b[i][j]:
                    row[a]=n;stack.append(j)
        while stack:
            i=stack.pop()
            y=0 if i==x else (int(rand()<.5) if r=='ARW' else (1+z[i])%m)
            for _ in range(z[i]+1-y):
                j=L[i].pop()
                if j<n:stack.append(j)
            z[i]=y
        cnt[l,tuple(z[:x]+z[x+1:]),int(rand()<t**sum(map(len,L)))]+=1
    assert set(cnt)<=set(expected)
    err=lambda key: abs(cnt[key]/N-expected[key])
    score=max(err(key)/((max(0,w*(1-w)/N))**.5+1/N) for key,w in expected.items())
    print(name,r,N,len(expected),'abs %.6g std %.6g'%(max(map(err,expected)),score),flush=True)
    assert score<6
if __name__=='__main__':
    for case in itertools.chain(allcases(),symmetric_edge_cases(),[('one',np.zeros((1,1)),[0],'SSM',np.zeros((1,1)))]):run(*case)
