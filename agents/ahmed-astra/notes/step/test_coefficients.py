"""Finite-volume verification using exact power series at zero retention."""
import itertools
from fractions import Fraction as F
from functools import lru_cache
D=4

def power_add(out, a, weight, delay=0):
    for k in range(D+1-delay):
        out[k+delay]+=weight*a[k]

def compute(n,s,c,dist):
    zero=[F(0)]*(D+1)
    @lru_cache(None)
    def rec(S,B,V,jumps_left):
        if not B:
            return [F(sum(S))]+zero[1:],[F(len(V))]+zero[1:]
        i=B[0]
        v=tuple(sorted(set(V+(i,))))
        E=zero.copy()
        W=zero.copy()
        for j,pj in [(1,s),(0,1-s)]:
            newS=S[:i]+(j,)+S[i+1:]
            for ds in itertools.product(range(n),repeat=1+S[i]-j):
                prob=pj
                delay=0
                b=B[1:]
                for d in ds:
                    if d:
                        prob*=dist[d]
                        b+=((i+d)%n,)
                        delay+=1
                if delay>jumps_left or not prob: continue
                e,w=rec(newS,b,v,jumps_left-delay)
                for k,mult in enumerate([(1,),(1,-1),(1,-2,1)][ds.count(0)]):
                    power_add(E,e,prob*mult,k+delay)
                    power_add(W,w,prob*mult,k+delay)
        return E,W
    def law(B):
        E=zero.copy()
        W=zero.copy()
        for S in itertools.product((0,1),repeat=n):
            e,w=rec(S,B,(),D)
            for k in range(1<<n):
                prob=F(1)
                for i,x in enumerate(S):
                    prob*=((c if x else -c) if k>>i&1 else (s if x else 1-s))
                power_add(E,e,prob,2*k.bit_count())
                power_add(W,w,prob,2*k.bit_count())
        E[0]-=n*s
        E[2]-=n*c
        return E,W
    E,W=law((0,))
    assert W[0]==1
    kappa=E.copy()
    for j in range(D+1):
        for k in range(j):
            kappa[j]-=W[j-k]*kappa[k]
    assert kappa[:3]==[0,0,s*(1-s)*sum(x**2 for x in dist)-c]
    for m in range(2,n+1):
        for B in itertools.combinations(range(n),m):
            E,W=law(B)
            for k,x in enumerate(kappa):
                power_add(E,W,-x,k)
            target=s**2*(1-s)**2*sum(dist[(i-j)%n]**3 for i in B for j in B)
            print(B, 'residual coefficients 0..3', *E[:4], 'predicted cubic',target)
            assert E[:4]==[0,0,0,target]
    rec.cache_clear()

if __name__=='__main__':
    compute(2,F(1,3),F(3,4),[0,F(1)])
    compute(3,F(2,5),F(-1,3),[0,F(1,2),F(1,2)])
    compute(4,F(5,7),F(1,11),[0,F(1,4),F(1,2),F(1,4)])
