from joint import *
# Old holes only. First run independent exterior equilibrium chips to U.
def verify(t):
    name,P,U,r,Q=t
    if Q is not None:return
    s=lib.restrict(P,U)
    p=law(s,r);y=law(P,r);B=r-1 if type(r)==int else 1
    c=np.maximum(0.,1-P.sum(1));cs=c[U]
    c[list(set(range(len(P)))-set(U))]=0
    # relabel parity if needed
    m=0.;low=1.;gain=0.
    hi=0.
    for bits in itertools.product([0,1],repeat=B):
        f=np.cumsum([0]+list(bits))
        a=np.zeros(len(U),int);a[0]=1;a[-1]=1
        b=np.zeros(len(P),int);b[U]=a
        v=joint(P,y,b,f,c)
        if U[0]%2:v={(j,i):z for (i,j),z in v.items()}
        u=defaultdict(float)
        # All supplied domains add one site. Process the independent new
        # height first, walking by P to an outstanding demand or the sink.
        j=next(x for x in range(len(P)) if x not in U)
        mu=r[-1] if isinstance(r,tuple) else [1/r]*r
        initial=defaultdict(float)
        for num,w in enumerate(mu):
            D={(tuple(b),0,0):w}
            for _ in range(num):
                E=defaultdict(float)
                for (z,l1,l2),x in D.items():
                    T=P.copy();T[np.array(z)>0,:]=0
                    g=G(T)[j].copy()
                    for i in np.where(np.array(z)>0)[0]:
                        edge=list(z);edge[i]-=1
                        E[tuple(edge),l1,l2]+=x*g[i];g[i]=0.
                    E[z,l1+1,l2]+=x*(g[::2]@c[::2])
                    E[z,l1,l2+1]+=x*(g[1::2]@c[1::2])
                    E[z,l1,l2]+=x*g[j]*(1-P[j].sum())
                D=E
            for z,w0 in D.items():initial[z]+=w0
        assert abs(sum(initial.values())-1)<1e-10
        for (z,l1,l2),w in initial.items():
            if U[0]%2:l1,l2=l2,l1
            sub=joint(s,p,np.array(z)[U],f,cs)
            for (i,k),e in sub.items():u[(i+l1,k+l2) if i>=0 else (-1,-1)]+=w*e
        for i,x in enumerate(U):
            h=G(P)[j,x]/G(P)[x,x]
            left=np.convolve(marks({(n,):w for n,w in enumerate(mu)},[h]),np.diff(np.r_[1,single(s,p,i,f),0])*(-1))
            right=single(P,y,x,f)
            hi=max(hi,max(left[::-1].cumsum()[::-1][1:]-right))
        low=min(low,u[-1,-1]-v[-1,-1])
        gain=max(gain,joint(s,p,a,f,cs)[-1,-1]-u[-1,-1])
        m=max(m,lib.dominated(dict(u),v))
    print(name, 'hit deficit',hi,'deficit %.3g min success gap %.6g max improvement %.6g'%(m,low,gain),flush=True)
    assert max(m,hi)<1.e-10
for t in cases():verify(t)
