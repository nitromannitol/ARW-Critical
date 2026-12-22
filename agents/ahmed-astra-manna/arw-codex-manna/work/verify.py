"""Check the examples with the supplied samplers and the covariance identity by marked stationary avalanches."""
from returns import *
from backward import back
sys.path.insert(0,'inputs/round2-fable')
import engine
def sym_check(P,r):
    p=pi(P,r);G0=G(P);n=len(P)
    exits=list(np.where(P.sum(1)<1-1.e-14)[0]);L=(1-P.sum(1))
    ps=G0*L[None,:]
    C={};H={}
    # C_S(j,w) = -Cov(X_S, L_w') for a single stationary addition at j;
    # H_S(j) = E binom(X_S,2).
    def add(S,k,Ck,tail):
        if S not in C:C[S]=np.zeros((n,n));H[S]=np.zeros(n)
        C[S]+=Ck
        H[S]+=(k-1)*tail
    if r=='ARW':
        from collections import defaultdict
        N=engine.Net(P,rule(r));R=(N.heights()-N.mean(N.pi()))@N.G
        for j in range(n):
            d=defaultdict(float)
            for h,v in p.items():
                for st,a in N.add_init(h,j).items():d[st]+=v*a
            for sz in [1,2]:
                for S in itertools.combinations(exits,sz):
                    res=N.absorb(d,marked={(i,n) for i in S},kmax=n)
                    for k,c in enumerate(np.cumsum(res,axis=0)):
                        add(S,k+1,np.eye(n)[:,j:j+1]@(c@R)[None,:],np.eye(n)[:,j]*(1-c.sum()))
    else:
        from backward import build,sp,sl
        x,hs,ab,to,fr,pr,s,c=build(P,r,p,np.eye(n,dtype=int))
        N=len(x);Id=sp.identity(N,format='csc');R=(hs-mean(p))@G0
        for sz in [1,2]:
            for S in itertools.combinations(exits,sz):
                t=c*np.isin(s,S)
                def matrix(k):
                    ix=t==k
                    return sp.csc_matrix((pr[ix],(to[ix],fr[ix])),shape=(N,N))
                lu=sl.splu(Id-matrix(0));a=matrix(1);b=matrix(2);c3=matrix(3)
                y=lu.solve(x);z=np.zeros_like(x);v=np.zeros_like(x);cum=y[ab].copy()
                for k in range(1,int(np.max(hs.sum(1)))+2):
                    add(S,k,cum.T@R,1.-cum.sum(0))
                    y,z,v=lu.solve(a@y+b@z+c3@v),y,z
                    cum+=y[ab]
    diag=[];err=[]
    for i in exits:
        A=C[(i,)][:,i]*L[i]
        diag.extend(A);err.extend(abs(A-H[(i,)]))
    for i,w in itertools.combinations(exits,2):
        B=C[(i,)][:,w]*L[w]+C[(w,)][:,i]*L[i]
        err.extend(abs(B-(H[(i,w)]-H[(i,)]-H[(w,)])))
    return min(diag),max(err)
if __name__=='__main__':
    for T,P,U,r,Q in newexamples():
        a=pi(Q,r,True);b=lib.marg(pi(P,r,True),U)
        print(T,'smaller',mean(a),'larger',mean(b),'total diff',sum(mean(b)-mean(a)),'gap',(mean(b)-mean(a))@G(Q),'empty probabilities',a[(0,)*3],b[(0,)*3])
        if T=='edge0.125':
            N=engine.Net(Q,rule('SSM'))
            z=N.H(0)[:,0]
            _,J=N.absorb(N.sampler_init(),marked={(2,3)},moment=True)
            print('Cov sampler J2 vs H(0,0) directly',J@z-J.sum()*(N.pi()@z))
    print('one site sym',sym_check(np.zeros((1,1)),'SSM'))
    for T,P,U,r,Q in allcases():
        print(T,r,'min diagonal and max absolute identity error, smaller/larger',sym_check(Q,r),sym_check(P,r))
