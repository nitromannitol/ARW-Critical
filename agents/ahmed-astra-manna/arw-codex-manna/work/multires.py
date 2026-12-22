"""Check inclusion-exclusion for simultaneous full reserves at stores."""
from returns import *
from functools import lru_cache
def subsets(S):
    for r in range(len(S)+1):yield from itertools.combinations(S,r)
def trace(P,S):
    if not S:return np.zeros((0,0))
    Q=np.eye(len(S))-np.linalg.inv(G(P)[np.ix_(S,S)])
    Q[abs(Q)<1.e-14]=0.
    return Q
def data(P,r):
    n=len(P);b=rule(r)[0]
    @lru_cache(maxsize=None)
    def dist(S):
        W=tuple(i for i in range(n) if i not in S)
        return pi(trace(P,W),r) if W else {():1.}
    lo=1; key=()
    for S in subsets(range(n)):
        W=[i for i in range(n) if i not in S]
        d=dist(S)
        for z in d:
            J=[i for i,v in enumerate(z) if v==b]
            v=sum((-1/(1+b))**len(U)*dist(tuple(sorted(S+tuple(W[i] for i in U)))).get(tuple(t for j,t in enumerate(z) if j not in U),0.) for U in subsets(J))
            if v<lo:lo=v;key=(S,z)
    return lo,key
if __name__=='__main__':
    for name,P,U,r,Q in itertools.chain(allcases(),symmetric_edge_cases(),[('one',np.zeros((1,1)),[0],'SSM',np.zeros((1,1)))]):
        print(name,r,data(P,r),data(Q,r),flush=True)
