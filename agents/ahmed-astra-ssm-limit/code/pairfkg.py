import numpy as np,itertools,collections
from arrowfkg import configs,fail
def probes(q,pinned=False):
    n=len(q)
    for t in itertools.product(range(2+max(q)),repeat=n):
        if max(t)<2 or sum(t)>n+q[0]+q[-1]:continue
        C,X=configs(t,q);S=collections.Counter()
        for w in X:
            s=[];v=0
            for u in q:
                s.extend([sum(w[v:v+b]) for b in range(2,u+1,2)])
                v+=u
            S[tuple(s)]+=1
        for x,y in itertools.combinations(S,2):
            u=tuple(map(min,x,y));v=tuple(map(max,x,y))
            if not S[u]*S[v]:
                print('fail',q,t,x,y,u,v,[S[z] for z in [x,y,u,v]],flush=True);return
    print('pass',q,flush=True)
if __name__=='__main__':
 for q in [(4,2),(4,4),(2,4,2),(4,2,2),(2,2,4,2),(2,4,4,2),(4,4,4),(4,2,4,2)]:
    probes(q)
