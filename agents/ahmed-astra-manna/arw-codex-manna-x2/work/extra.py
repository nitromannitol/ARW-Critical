from joint import *
# Old holes only. First run independent exterior equilibrium chips to U.
def bonus(P,U,r):
    V=sorted(set(range(len(P)))-set(U))
    if not V:return {((0,)*len(U),(0,0)):1.}
    H=G(lib.restrict(P,V))@P[np.ix_(V,U)]
    mu=r[-1] if isinstance(r,tuple) else [1/r]*r
    d={(0,)*len(U):1.}
    for h in H:
        nxt=defaultdict(float)
        for k,pr in enumerate(mu):
            q=d
            for _ in range(k):
                new=defaultdict(float)
                for x,w in q.items():
                    new[x]+=w*(1-sum(h))
                    for i,t in enumerate(h):
                        z=list(x);z[i]+=1;new[tuple(z)]+=w*t
                q=new
            for x,w in q.items():nxt[x]+=w*pr
        d=nxt
    return d
def verify(t):
    name,P,U,r,Q=t
    if Q is not None:return
    s=lib.restrict(P,U)
    p=law(s,r);y=law(P,r);B=r-1 if type(r)==int else 1
    c=np.maximum(0.,1-P.sum(1));cs=c[U]
    c[list(set(range(len(P)))-set(U))]=0
    # relabel parity if needed
    m=0.;low=1.;gain=0.;d=bonus(P,U,r)
    for bits in itertools.product([0,1],repeat=B):
        f=np.cumsum([0]+list(bits))
        a=np.zeros(len(U),int);a[0]=1;a[-1]=1
        b=np.zeros(len(P),int);b[U]=a
        v=joint(P,y,b,f,c)
        if U[0]%2:v={(j,i):z for (i,j),z in v.items()}
        u=defaultdict(float)
        for x,w in d.items():
            # add a transparent vertex for each supplied input. All tests here have a single exterior site.
            if sum(x)==0:sub=joint(s,p,a,f,cs)
            else:
                J=[i for i,n in enumerate(x) for _ in range(n)]
                n=len(U)+len(J);new=np.zeros((n,n));new[:len(U),:len(U)]=s
                for j,i in enumerate(J):new[len(U)+j,i]=1.
                sub=joint(new,{z+(1,)*len(J):v0 for z,v0 in p.items()},np.r_[a,[0]*len(J)],f,np.r_[cs,[0]*len(J)])
            for z,e in sub.items():u[z]+=w*e
        low=min(low,u[-1,-1]-v[-1,-1])
        gain=max(gain,joint(s,p,a,f,cs)[-1,-1]-u[-1,-1])
        m=max(m,lib.dominated(dict(u),v))
    print(name,'deficit %.3g min success gap %.6g max improvement %.6g'%(m,low,gain),flush=True)
    assert m<1.e-10
for t in cases():verify(t)
