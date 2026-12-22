"""Reverse exits, one past step. For threshold models group complete topplings, with moment marking one of the sinks."""
from reproduce import *
import scipy.sparse as sp
import scipy.sparse.linalg as sl
import itertools,collections

def build(P,r,p,inp):
    n=len(P); states=[];ids={};init=[];to=[];fr=[];prob=[];src=[];cnt=[];ab=[]
    def sid(x):
        if x not in ids:
            ids[x]=len(states);states.append(x)
        return ids[x]
    for h,pr in p.items():
        for j in range(len(inp)):
            if not any(inp[j]):continue
            init.append((sid(tuple(np.array(h)+inp[j])),j,pr))
    a=2 if r=='SSM' else 3
    nextrow=[]
    for i,row in enumerate(P):
        pp=np.r_[row,1-sum(row)]
        ways=collections.defaultdict(float)
        for d in itertools.product(np.where(pp>1e-15)[0],repeat=a):
            z=np.bincount(d,minlength=n+1);z[i]-=a
            ways[tuple(z)]+=np.prod(pp[list(d)])
        nextrow.append([(np.array(z[:-1]),z[-1],v) for z,v in ways.items()])
    for t,h in enumerate(states):
        i=next((i for i,v in enumerate(h) if v>=a),None)
        if i is None: ab.append(t);continue
        for z,c,v in nextrow[i]:
            to.append(sid(tuple(z+h)));fr.append(t);prob.append(v);src.append(i);cnt.append(c)
    N=len(states);x=np.zeros((N,len(inp)))
    for u,j,w in init:x[u,j]+=w
    return x,np.array(states)[ab],np.array(ab),np.array(to),np.array(fr),np.array(prob),np.array(src),np.array(cnt)
def back(P,r,p,inp,allsets=True):
    n=len(P);x,H,ab,to,fr,pr,s,c=build(P,r,p,inp)
    N=len(x);Id=sp.identity(N,format='csc')
    exits=np.where(P.sum(1)<1-1.e-14)[0]
    L=(H-mean(p))@G(P)
    for sz in range(1,len(exits)+1):
        if not allsets and sz!=1:continue
        for S in itertools.combinations(exits,sz):
            t=c*np.isin(s,S)
            def matrix(k):
                ix=t==k
                return sp.csc_matrix((pr[ix],(to[ix],fr[ix])),shape=(N,N))
            lu=sl.splu(Id-matrix(0))
            R=[matrix(j) for j in range(1,max(t)+1)]
            if not R: continue
            X=[lu.solve(x)]; C=np.zeros((len(inp),n))
            for k in range(1,int(x.shape[1]*0+sum(np.max(H,0))+np.max(np.sum(inp,axis=1)))+1):
                C=C+X[-1][ab].T@L
                yield S,k,C.copy()
                y=sum(T@z for T,z in zip(R,X[::-1]))
                if not np.any(y):break
                if len(X)==len(R):X.pop(0)
                X.append(lu.solve(y))
def check(P,r,show=False):
    n=len(P);p=pi(P,r)
    if r=='ARW':
        sys.path.insert(0,'inputs/round2-fable')
        from engine import Net
        N=Net(P,rule(r));g=(N.heights()-mean(p))@N.G
        def direct():
            for j in range(n):
                d=collections.defaultdict(float)
                for h,v in p.items():
                    for st,a in N.add_init(h,j).items(): d[st]+=a*v
                for sz in range(1,n+1):
                    for S in itertools.combinations(range(n),sz):
                        res=N.absorb(d,marked={(i,n) for i in S},kmax=n)
                        for k,c in enumerate(np.cumsum(res,axis=0)):
                            yield S,k+1,(c@g)[None,:]
        data=direct()
    else:data=back(P,r,p,np.eye(n,dtype=int))
    a=list(data)
    if not a:return
    worst=min(a,key=lambda z:z[2].min());mi=worst[2].min();ma=max(A.max() for S,k,A in a)
    print('min, max lower-tail covariance',mi,ma,'tests',sum(A.size for S,k,A in a))
    if mi < -1.e-9 or show:print('worst',worst)
    return mi
if __name__=='__main__':
    for T,P,U,r,Q in examples():
        print(T,r,'smaller then larger')
        check(Q,r);check(P,r)
    print('one site');check(np.zeros((1,1)),'SSM')
    for T,P,V,U in list(nested())[1:]:
        print(T);check(restrict(P,V),'SSM');check(P,'SSM')
