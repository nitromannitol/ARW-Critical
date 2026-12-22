"""Replay the one phase picked by all-empty and test the final portions of
the transparent experiment. A second solve uses the stationary C solver."""
from test import *
from trace import trace
import random,math
from bisect import bisect_right
from itertools import product
random.seed(45157)
def run(p,k,T,N):
    n=len(p); S=sorted(set(range(n))-set(T))
    law0=law(trace(p,S),k) if S else {():1.}
    ref=sum(v for h,v in law(p,k).items() if not any(h[i] for i in T))
    cv=np.cumsum(list(law0.values()));st=list(law0)
    cp=np.cumsum(p,axis=1).tolist()
    hits=0;freq=0;mean=0;cap=0
    rand=random.random
    for it in range(N):
        start=[0]*n
        for j,v in zip(S,st[min(len(st)-1,bisect_right(cv,rand()))]):start[j]=v
        arrows=[[] for _ in p];coins=[[] for _ in p]
        def fire(budget,phase=None):
            h=start.copy();count=[0]*n;C=[0]*n
            lst=[]
            if phase is not None:
                for j,r in zip(T,phase):h[j]=r;lst.extend([j]*(B-r))
            else:
                for j,r in zip(T,budget if budget is not None else [B]*len(T)):lst.extend([j]*r)
            while lst:
                i=lst.pop()
                if count[i]==len(arrows[i]):arrows[i].append(bisect_right(cp[i],rand()))
                j=arrows[i][count[i]];count[i]+=1
                if j==n:continue
                if phase is None and j in T:
                    C[j]+=1
                    if budget is None:lst.append(j)
                    continue
                if k:r=(h[j]+1)%k
                else:
                    if C[j]==len(coins[j]):coins[j].append(int(rand()<.5))
                    r=coins[j][C[j]];C[j]+=1
                lst.extend([j]*(h[j]+1-r));h[j]=r
            return [count[j] for j in T],[C[j] for j in T],[h[j] for j in T]
        B=(k or 2)-1
        # Unrestricted forwarding at T with B initial sends.
        u,c,_=fire(None)
        assert u==[B+a for a in c]
        mean+=sum(u);cap+=sum(u)>32
        if k:
            phase=[(-a)%k for a in c]
            actual,_,h=fire(None,phase)
            ok=not any(h)
            assert ok==(actual==u)
            q=[a//k*k for a in u]
            while any(q) and it<200:
                t=[a-b for a,b in zip(u,q)]
                _,d,_=fire(t)
                nq=[min(e,((a-b+k-1)//k)*k) for a,b,e in zip(c,d,q)]
                if nq==q:break
                q=nq
            if it<200:assert ok==(not any(q))
            hits+=ok
            if it<50:
                for g in product(range(k),repeat=len(T)):
                    actual,_,h=fire(None,g)
                    assert (not any(h))==(ok and tuple(phase)==g)
        else:
            # ARW has no deterministic phase. At the transparent
            # counts, test its final bits with stationary initial bits.
            z=[int(rand()<.5) for j in T]
            for j in T:
                while len(coins[j])<c[T.index(j)]:coins[j].append(int(rand()<.5))
            sole=all((coins[j][r-1] if r else b)==0 for j,r,b in zip(T,c,z))
            # replay with one unit capacity
            # fire uses B for the initial supply
            _,_,h=fire(None,z)
            if not any(h):assert sole
            hits+=not any(h)
    factor=k**len(T) if k else 1
    obs=hits/N;target=ref*factor
    err=abs(obs-target);se=math.sqrt(max(0,target*(1-target))/N)
    bd=B*np.sum(G(p)[np.ix_(T,T)])
    print('   ',T,'test %.6f ref %.6f se %.6f sends %.4f ref %.4f cap %.4f'%(obs,target,se,mean/N,bd,cap/N))
    assert err<6*se+3./N
if __name__=='__main__':
    for name,p,U,k,t in list(tests())+[('one',np.zeros((1,1)),[0],2,None)]:
        print(name)
        for r in ([t,p] if t is not None else [p]):
            run(r,k,sorted(set([U[0],U[-1]])),3200)
