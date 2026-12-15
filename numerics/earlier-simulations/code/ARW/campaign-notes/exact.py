"""Small wired intervals. Every occupied position has one particle.
Choose the least active position and route any jump as a walk up to a vacancy.
The maximum of a returning excursion determines which sleepers are activated.
Uses double precision unless inspecting the transition graph itself.
"""
import numpy as np
from scipy import sparse
from scipy.sparse import linalg
from collections import deque
import itertools as it, sys

def transition(n,state,s):
    o,act=state
    x=(act&-act).bit_length()-1
    p=s if np.isscalar(s) else s[x]
    yield (o,act^(1<<x)),p
    for d in (-1,1):
        mask=act
        k=1
        while True:
            y=x+k*d
            if y<0 or y>=n or (o>>y)&1==0:
                z=(1<<y) if 0<=y<n else 0
                yield ((o^(1<<x))|z,(mask^(1<<x))|z),(1-p)/(2*k)
                break
            mask|=1<<y
            yield (o,mask),(1-p)/(2*k*(k+1))
            k+=1

def law(n,s):
    full=(1<<n)-1
    start=(full,full)
    states={start:0}
    queue=deque([start])
    A,B=[],[]
    while queue:
        q=queue.popleft()
        i=states[q]
        for state,p in transition(n,q,s):
            if state[1]==0:
                B.append((i,state[0],p))
            else:
                if state not in states:
                    states[state]=len(states)
                    queue.append(state)
                A.append((i,states[state],p))
    def matrix(data,ncol):
        if not data: return sparse.csr_matrix((len(states),ncol))
        u,v,w=zip(*data)
        return sparse.csr_matrix((w,(u,v)),shape=(len(states),ncol))
    T=sparse.eye(len(states),format='csc')-matrix(A,len(states)).T
    Q=matrix(B,1<<n)
    e=np.zeros(len(states))
    e[0]=1
    if n<=8:
        v=linalg.spsolve(T,e)
    else:
        v=e.copy()
        while True:
            w=v+e-T@v
            if abs(w-v).sum()<1e-12: break
            v=w
    ans=v@Q
    assert abs(ans.sum()-1)<1e-8, ans.sum()
    return ans

def zeta(p):
    a=p.copy()
    for k in range(len(p).bit_length()-1):
        q=a.reshape((-1,2,1<<k))
        q[:,0,:]+=q[:,1,:]
    return a

def lattice_tests(p):
    """Return largest positive log-submod violation and across all subsets."""
    n=len(p).bit_length()-1
    vals=[-1,None]
    for i,j in it.combinations([1<<i for i in range(n)],2):
        idx=np.arange(len(p))
        idx=idx[idx&(i|j)==0]
        v=np.log(p[idx]*p[idx|i|j]/(p[idx|i]*p[idx|j]))
        x=v.argmax()
        if v[x]>vals[0]:vals=v[x],(i,j,idx[x])
    return vals

def upper_set(v):
    """maximum sum v(B) over up-sets"""
    import networkx as nx
    G=nx.DiGraph()
    n=len(v).bit_length()-1
    G.add_nodes_from([-1,-2])
    for i,x in enumerate(v):
        if x>=0:G.add_edge(-1,i,capacity=x)
        else:G.add_edge(i,-2,capacity=-x)
        for j in range(n):
            if not i&(1<<j):G.add_edge(i,i|(1<<j),capacity=2.)
    val,(S,T)=nx.minimum_cut(G,-1,-2)
    return v[v>0].sum()-val,S-{-1}

if __name__=='__main__':
    s=float(sys.argv[1])
    p0=np.ones(1)
    for n in range(1,int(sys.argv[2])+1):
        p=law(n,s)
        np.savetxt('notes/data/law_{}_{}.txt'.format(n,s),p)
        v=p.reshape((2,-1)).sum(axis=0)-p0
        a=zeta(p)
        mean=a[1<<np.arange(n)]
        print(n, 'mean',mean,'min ratios/by deletion', (v/p0).min(),(v/p0).max())
        if n>1:
            print('lattice test',lattice_tests(p), 'moment',lattice_tests(a), 'vacancy', lattice_tests(zeta(p[::-1])))
            print('upset',upper_set(-v)[0], 'worst inc',zeta(v)[1:].min(), 'worst dec',zeta(v[::-1])[1:].max())
        p0=p

