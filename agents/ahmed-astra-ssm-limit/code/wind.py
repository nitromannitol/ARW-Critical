from paircover import *
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from functools import lru_cache
def pairs(n):
 if not n:
    yield []
 elif len(n)%2:
    for i in n:
        for a in pairs(n-{i}):yield a+[2**i]
 else:
    i=min(n)
    for j in n-{i}:
        for a in pairs(n-{i,j}):yield a+[2**i+2**j]
@lru_cache(None)
def getmat(m):
 rows=[];cols=[]
 for grp in pairs(set(range(m))):
    d={}
    start=cols[-1]+1 if cols else 0
    for j in range(2**(m-1)):
       y=tuple(bin(x&j).count('1')%2 for x in grp if x&(x-1))
       if y not in d:d[y]=start+len(d)
       rows.append(j);cols.append(d[y])
    cols.append(start+len(d)-1);rows.append(-1)
 dd=[(a,b) for a,b in zip(rows,cols)if a>=0]
 rows,cols=zip(*dd)
 A=coo_matrix((np.ones(len(rows)),(rows,cols))).tocsr()
 return A
def check(p,lp=False):
 p=p/p.sum()
 m=int(np.log2(len(p)))
 X=2*(np.arange(2**m)[:,None]//2**np.arange(m)%2)-1.
 a=np.max(abs(X.T@(p[:,None]*X)).sum(0))-2
 if a>1.e-7 or not lp:return a
 A=getmat(m)
 r=linprog(np.zeros(A.shape[1]),A_eq=A,b_eq=p[:2**(m-1)],method='interior-point',options={'tol':1.e-9})
 if not r.success and r.status!=2:print('failed',r.status)
 return 1 if not r.success else a
def wind(D,full=True,lp=False):
 n=int(np.log2(len(D)))
 w=(-2.,None)
 for m in range(n,2,-1) if full else [n]:
    for arr in itertools.combinations(range(n),m):
        rest=list(set(range(n))-set(arr))
        mat=D.reshape([2]*n).transpose(rest+list(arr)).reshape(-1,2**m)
        for j,r in enumerate(mat):
            p=r*r[::-1]
            t=check(p,lp)
            if t>w[0]:w=(t,(arr,j))
            if t>1.e-8:return w
 return w
if __name__=='__main__':
 for n in range(3,12):
    D=law(n)
    print(n,wind(D,n<=10),flush=True)
 for n in range(3,10):
    D=law(n)
    print('lp',n,wind(D,False,True),flush=True)
