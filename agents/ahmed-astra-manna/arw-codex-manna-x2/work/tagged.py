"""Tag the reserve in each trial. Checks a single advance decision on every supplied comparison.
Uses the absorption solver of agent x1 and the LP equalities from that agent's advance.py."""
from joint import *
import sys,importlib.util
from scipy.optimize import linprog
from scipy.linalg import qr
sys.path.insert(0,'../arw-codex-manna-x1/work')
spec=importlib.util.spec_from_file_location('xtrace','../arw-codex-manna-x1/work/trace.py')
tr=importlib.util.module_from_spec(spec);spec.loader.exec_module(tr)
def deficit_flow(a,b):
    import networkx as nx
    graph=nx.DiGraph()
    for i,v in a.items():
        graph.add_edge("s",(0,i),capacity=max(0.,v))
        for j in b:
            if all(t<=w for t,w in zip(i,j)):graph.add_edge((0,i),(1,j),capacity=2.)
    for i,v in b.items():graph.add_edge((1,i),"t",capacity=max(0.,v))
    return max(abs(sum(a.values())-1),abs(sum(b.values())-1),1-nx.maximum_flow_value(graph,"s","t",flow_func=nx.algorithms.flow.edmonds_karp))
def kernel(P,x,r):
    S=[i for i in range(len(P)) if i!=x]
    T=tr.trace(P,S)
    q=law(T,r) if S else {():1.}
    p=law(P,r)
    B=r-1 if isinstance(r,int) else 1
    pr=np.zeros((B+1,len(q)))
    j={h:i for i,h in enumerate(q)}
    for z,w in p.items():
        pr[z[x],j[tuple(z[i] for i in S)]]=w
    def init(h):
        a=np.zeros(len(P),int);a[S]=h
        return [(a,np.eye(len(P),dtype=int)[x],1.)]
    out,A=tr.solve(P,r if isinstance(r,int) else 0,S,[init(h) for h in q])
    T=np.zeros((len(q),len(q)))
    for i,z in enumerate(out):T[:,j[tuple(z[l] for l in S)]]=A[:,i]
    mu=np.ones(B+1)/(B+1)
    u=np.array(list(q.values()))
    # gamma[h,l,i] is the joint mass, before any random continuation
    n=len(q);gamma=np.zeros((B+1,B+1,n))
    if B==1:
        gamma[1,1]=mu[1]*u
        gamma[1,0]=pr[1]-gamma[1,1]
        gamma[0,0]=pr[0]
    else:
        ind=[(h,l) for h in range(B+1) for l in range(h+1)]
        M=np.zeros((2*(B+1)*n,len(ind)*n))
        for k,(h,l) in enumerate(ind):
            M[h*n:(h+1)*n,k*n:(k+1)*n]=np.eye(n)
            M[(B+l+1)*n:(B+l+2)*n,k*n:(k+1)*n]=np.linalg.matrix_power(T,h-l).T
        b=np.r_[pr.ravel(),np.outer(mu,u).ravel()]
        _,R,J=qr(M.T,pivoting=True)
        piv=J[:np.sum(abs(np.diag(R))>1.e-12)]
        res=linprog(np.zeros(M.shape[1]),A_eq=M[piv],b_eq=b[piv],method='revised simplex',options={'tol':1.e-11})
        assert res.success
        for k,(h,l) in enumerate(ind):gamma[h,l]=res.x[k*n:(k+1)*n]
    err=max(-np.min(gamma),np.max(abs(pr-gamma.sum(1))))
    post=[]
    for l in range(B+1):
        end=sum(gamma[h,l]@np.linalg.matrix_power(T,h-l) for h in range(l,B+1))
        err=max(err,max(abs(end-mu[l]*u)))
        pile={}
        for h in range(l,B+1):
            for w,z in zip(gamma[h,l],q):
                a=np.zeros(len(P),int);a[S]=z;a[x]=h-l
                if w>0:pile[tuple(a)]=w/mu[l]
        post.append(pile)
    return post,err
def run(t):
    name,P,U,r,Q=t; n=len(P)
    x=next((i for i in range(n) if i not in U),0)
    S=[i for i in range(n) if i!=x]
    if Q is None:
        Q=np.zeros_like(P);Q[np.ix_(S,S)]=P[np.ix_(S,S)]
    q=law(tr.trace(Q,S),r) if S else {():1.}
    p={tuple(list(k[:x])+[0]+list(k[x:])):w for k,w in q.items()}
    post,err=kernel(P,x,r)
    c=1-P.sum(1);c[c<1.e-15]=0.
    B=len(post)-1;deficit=0.;gap=0.
    for f in itertools.product((0,1),repeat=B):
        f=np.cumsum([0]+list(f))
        for d in [[],S[:1],S[:2]]:
            a=np.zeros(n,int);a[d]=1
            lower=joint(Q,p,a,f,c)
            for y in post:
                # No demand at x, so compulsory first jumps for extra inputs there have no effect
                upper=joint(P,y,a,f,c)
                deficit=max(deficit,deficit_flow(lower,upper))
                gap=max(gap,lower[-1,-1]-upper[-1,-1])
    print('%-12s reserve error %.3g max deficit %.3g success gain %.5g'%(name,err,deficit,gap),flush=True)
    assert max(deficit,err)<1e-10
if __name__=='__main__':
    for t in cases():run(t)
    run(('input site',np.zeros((1,1)),[],2,None))
