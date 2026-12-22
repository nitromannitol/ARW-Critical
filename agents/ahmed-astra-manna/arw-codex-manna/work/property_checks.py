"""Run from the workspace root with the solver Python. No inputs written.
Joint report computation adapted from x2's work/joint.py.
One coloured exit per parity class, with colours common to both walks."""
from returns import *
from functools import lru_cache
from collections import defaultdict
def report(P,p,demand,credit,c):
    n=len(P)
    @lru_cache(None)
    def boundary(d):
        stop=np.array(d)>0
        R=np.zeros((n,n+3))
        for i in range(n):
            R[i,n+i%2]=c[i]
            R[i,n+2]=max(0,1-P[i].sum()-c[i])
        T=P.copy();T[stop]=0.
        U=R.copy()
        for i in range(n):
            if stop[i]:U[i]=0;U[i,i]=1
        H=G(T)@U
        return H,P@H+R
    @lru_cache(None)
    def rec(state,d):
        if sum(d)>len(state): return {}
        if not state:return {(0,0):1.}
        i=state[-1];D=defaultdict(float)
        for j,v in enumerate(boundary(d)[int(i<0)][~i if i<0 else i]):
            if v<=1e-17:continue
            w=list(d)
            if j<n:w[j]-=1
            for pair,x in rec(state[:-1],tuple(w)).items():
                D[pair[0]+(j==n),pair[1]+(j==n+1)]+=v*x
        return D
    out=defaultdict(float)
    for eta,w in p.items():
        s=[]
        for i,l in enumerate(eta):
            a=credit[l];s+=[i]*a+[~i]*(l-a)
        for z,v in rec(tuple(s),tuple(demand)).items():out[z]+=v*w
    out[-1,-1]=max(0.,1-sum(out.values()))
    return dict(out)
def arwcheck(P,U,Q):
    r=lib.ARW(.36)
    h=np.zeros(len(P),int);h[U[0]]=1;h[U[-1]]+=1
    small=lib.stab(Q,r,h[U],hb=18);mid=lib.stab(P,r,h,hb=18)
    h[U[0]]+=1;big=lib.stab(P,r,h,hb=18)
    zero=lib.dominated(small,lib.marg(mid,U))
    order=lambda x,y:all(i<=j for i,j in zip(x,y)) and sum(y)-sum(x)<=1
    return max(zero,lib.dominated_order(mid,big,order),lib.dominated(lib.run(Q,lib.ARW(.5),hb=22 if len(Q)>6 else 18),lib.marg(lib.run(P,lib.ARW(.5),hb=22 if len(P)>6 else 18),U)))
def test(name,P,U,r,Q):
    p=pi(P,r);q=pi(Q,r);B=rule(r)[0]
    A=arwcheck(P,U,Q)
    c=np.maximum(0.,1-P.sum(1));m=0.;err=0.
    assert len(set((x-i)%2 for i,x in enumerate(U)))==1
    for bits in itertools.product([0,1],repeat=B):
        f=np.cumsum([0]+list(bits))
        for k1,k2 in [(1,1),(0,0),(1,0)]:
            a=np.zeros(len(U),int);a[0]+=k1;a[-1]+=k2
            b=np.zeros(len(P),int);b[U]=a
            u=report(Q,q,a,f,c[U]);v=report(P,p,b,f,c)
            if U[0]%2:v={(j,i):z for (i,j),z in v.items()}
            err=max(err,abs(1-sum(u.values())),abs(1-sum(v.values())))
            m=max(m,lib.dominated(u,v))
    print(name,r,'ARW %.3g reports %.3g mass %.3g'%(A,m,err),flush=True)
    assert max(m,err,A)<1e-9
if __name__=='__main__':
    for case in itertools.chain(allcases(),symmetric_edge_cases(),[('one',np.zeros((1,1)),[0],'SSM',np.zeros((1,1)))]):test(*case)
