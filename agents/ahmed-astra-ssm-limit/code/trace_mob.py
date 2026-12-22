from cov import *
from fast_return import seq
def table(P):
 n=len(P);N=1<<n
 tab={}
 I=np.eye(n)
 for m in range(N):
    s=np.flatnonzero(seq(n)[m]).tolist()
    if not len(s):
        tab[m]=np.ones(1);continue
    Q=I-np.linalg.inv(np.linalg.inv(I-P)[np.ix_(s,s)]) if False else np.eye(len(s))-np.linalg.inv(np.linalg.inv(I-P)[np.ix_(s,s)])
    Q[abs(Q)<1.e-12]=0.
    x,p=stat(Q)
    tab[m]=p[np.argsort(x@2**np.arange(len(s))[::-1])]
 return tab
def mob(P):
 n=len(P);N=1<<n
 T=table(P);w=[]
 for m in range(1,N):
    a=[i for i in range(n) if m&(1<<i)]
    b=[i for i in range(n) if not m&(1<<i)]
    y=np.zeros(1<<len(b))
    for s in range(N):
        if s&~m:continue
        l=sorted([i for i in a if s&(1<<i)]+b,reverse=True)
        t=sum(1 for i in a if s&(1<<i))
        idx=seq(len(b))@np.array([1<<(len(l)-l.index(i)-1) for i in b[::-1]],int)
        y+=(-2.)**t*T[(N-1-m)|s][idx.astype(int)]
    w.append([y.min(),m,y.argmin(),y.sum()])
 return min(w),w[-1]
if __name__=='__main__':
 for n in range(2,10):
    print(n,mob(kernel([n])),flush=True)
