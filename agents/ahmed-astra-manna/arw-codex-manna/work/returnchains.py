"""Stationary return histories on a punctured graph, read in reverse order.
Numerical test of the finite-poset identity and its one-sided remainder."""
from returns import *
import scipy.sparse as sp, scipy.sparse.linalg as sl
from collections import defaultdict
from functools import lru_cache
sys.path.insert(0,'inputs/round2-fable')
from engine import Net
prod=itertools.product
def leq(a,b):return all(x<=y for x,y in zip(a,b))
def minus(a,b):return tuple(x-y for x,y in zip(a,b))
def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def single(P,r,T):
    """Matrices with rows indexed by initial exterior state and columns by final state."""
    A=[i for i in range(len(P)) if i not in T]
    n,k=len(A),len(T)
    H=restrict(P,A); N=Net(H,rule(r)); z=(0,)*k
    hh=N.stable; sz=len(hh)
    a=pi(H,r) if n else {():1.}
    p=np.array([a.get(h,0) for h in hh])
    step=[]
    def add(out,a,m):
        if a in out:out[a]+=m
        else:out[a]=m
    for x in T:
        out={}
        add(out,z,np.eye(sz)*max(0.,1-sum(P[x])))
        for j,y in enumerate(T):
            if P[x,y]>0:add(out,tuple(int(u==j) for u in range(k)),np.eye(sz)*P[x,y])
        init=defaultdict(list)
        for i,h in enumerate(hh):
            for j,y in enumerate(A):
                if P[x,y]:
                    for s,w in N.add_init(h,j).items():init[s].append((i,P[x,y]*w))
        if init:
            S,_,rows,cols,vals,tags=N._explore(dict.fromkeys(init,1.))
            X=np.zeros((len(S),sz))
            for u,s in enumerate(S):
                for i,w in init.get(s,[]):X[u,i]+=w
            ix=[(u,N.six[h]) for u,(h,b) in enumerate(S) if sum(b)==0]
            arr,ab=np.array(ix).T
            W=np.zeros((len(vals),k))
            for l,(i,j) in enumerate(tags):
                if j==n:W[l]=P[A[i],T]/N.Ps[i]
            def mat(v):return sp.csc_matrix((v,(cols,rows)),shape=(len(S),)*2)
            lu=sl.splu(sp.identity(len(S),format='csc')-mat(vals*(1-W.sum(1))))
            marked=[mat(vals*w) for w in W.T]
            level={z:X}
            for l in range(n*N.B+2):
                nxt={}
                for q,X in level.items():
                    X=lu.solve(X)
                    O=np.zeros((sz,sz));O[:,ab]=X[arr].T
                    if O.max()>1.e-17:add(out,q,O)
                    for j,M in enumerate(marked):
                        a=M@X
                        if a.max()>1.e-17:add(nxt,plus(q,tuple(int(v==j) for v in range(k))),a)
                level=nxt
        assert abs(sum(out.values()).sum(1)-1).max()<1.e-9
        step.append(out)
    R=restrict(P,T)+P[np.ix_(T,A)]@G(H)@P[np.ix_(A,T)]
    for i,o in enumerate(step):
        assert abs(sum((p@M).sum()*np.array(v) for v,M in o.items())-R[i]).max()<1.e-8
    return p,step,np.linalg.det(np.eye(k)-R)

def paths(r,l):
    B,K,mu=rule(r)
    if r=='ARW':
        for h in prod(range(2),repeat=l+1):
            yield h[0],tuple(i+h[i]-h[0] for i in range(l+1)),2.**(-l-1)
    else:
        for x in range(B+1):
            yield x,tuple(i+(x-i)%(B+1)-x for i in range(l+1)),1./(B+1)

def estimate(p,step,r,l):
    k=len(step); z=(0,)*k; states=list(prod(range(l+1),repeat=k))[1:]
    sub={u:[v for v in states if v!=u and leq(v,u)] for u in states}
    ones=np.ones(len(p))
    def advance(out,delta):
        for i,m in enumerate(delta):
            for j in range(m):
                nex={}
                for w,a in out.items():
                    for v,F in step[i].items():
                        key=tuple(min(l,x+y) for x,y in zip(w,v))
                        if key in nex:nex[key]+=F@a
                        else:nex[key]=F@a
                out=nex
        return out
    C=defaultdict(float)
    for rows in prod(paths(r,l),repeat=k):
        start=tuple(a[0] for a in rows); pr=np.prod([a[2] for a in rows])
        t={u:tuple(row[1][x] for x,row in zip(u,rows)) for u in states}
        total=0.; saved={}
        for u in states:
            y=advance({z:ones},t[u])
            for v in sub[u]:
                for w,b in advance(saved[v],minus(t[u],t[v])).items():
                    if w in y:y[w]=y[w]-b
                    else:y[w]=-b
            saved[u]={w:b for w,b in y.items() if leq(u,w) and max(abs(b))>1.e-16}
            total+=sum(p@b for b in saved[u].values())
        C[start]+=pr*(1-total)
    return C

def test(name,P,r,T,caps):
    a=lib.marg(pi(P,r),T)
    p,step,det=single(P,r,T)
    err=[]
    for l in caps:
        M=estimate(p,step,r,l)
        deficit=min(M[h]-det*a.get(h,0.) for h in M)
        left=sum(M.values())-det
        assert deficit>-1.e-9 and left>-1.e-9 and (not err or left<err[-1]+1.e-8)
        err.append(left)
    print(name,r,'T',T,'delta %.9g'%det,'remaining masses',' '.join('%.8g'%x for x in err),'deficit %.2g'%deficit,flush=True)
if __name__=='__main__':
    for name,P,U,r,Q in itertools.chain(allcases(),symmetric_edge_cases(),[('one',np.zeros((1,1)),[0],'SSM',np.zeros((1,1)))]):
        for mode,H in [('large',P),('small',Q)]:
            tag=name+' '+mode
            test(tag,H,r,[0],[1,2,4] if r=='ARW' else [1,2,4,8])
            if len(H)>1:test(tag,H,r,[0,1],[1,2])
    for d in [1,3,5,8,12]:test('path in d=%d'%d,path(5)/d,'SSM',[2],[1,2,4,8,16])
