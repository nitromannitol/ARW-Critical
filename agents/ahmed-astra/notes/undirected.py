"""Weights for a prescribed finite retained graph with no losses.
Each outgoing direction probability divided out. Queue processed by order of arrivals."""
from functools import lru_cache
from collections import Counter
from itertools import product

def graphprob(G,r=.5,s=.5,uniform=False,sink=None):
 G=tuple(sorted(tuple(sorted(e)) for e in G))
 n=1+max(v for e in G for v in e)
 def put(bits,i,b): return bits[:i]+(b,)+bits[i+1:]
 @lru_cache(None)
 def jump(G,bits,q):
    if not q: return 1. if not G and (sink is None or bits[sink]==1) else 0.
    if len(G)<len(q):return 0.
    x=q[0];V=0.
    for e in set(G):
       if x not in e:continue
       y=sum(e)-x
       Gi=G.index(e)
       V+=arrival(G[:Gi]+G[Gi+1:],bits,q[1:],y)
    return V
 @lru_cache(None)
 def arrival(G,bits,q,y):
    a=bits[y]
    if a<0:
        return sum((r if c else 1-r)*arrival(G,put(bits,y,c),q,y) for c in (0,1))
    return sum((s if b else 1-s)*jump(G,put(bits,y,b),q+(y,)*(1+a-b)) for b in (0,1))
 return [arrival(G,(-1,)*n if uniform else put((-1,)*n,i,0),(),i) for i in range(n)]

