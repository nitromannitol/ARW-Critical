from check import *
from functools import lru_cache
def cachelaw(p): return tuple(p.items())
def single(P,p,x,credit):
    h=G(P)[:,x]/G(P)[x,x]
    t=h.copy(); t[x]=P[x]@h
    r=np.zeros(1+max(map(sum,p)))
    for v,w in p.items():
        a=credit[v[x]]
        u=list(v);u[x]-=a
        g=marks({tuple(u):w},t)
        r[a:a+len(g)]+=g
    return r[::-1].cumsum()[::-1][1:]
def fill(P,p,K,f):
    # independent hitting distributions, computed afresh after each hole
    @lru_cache(None)
    def hit(d):
        A=np.array(d)>0; M=P.copy();M[A]=0
        return G(M)*A[None,:]
    @lru_cache(None)
    def prob(state,d):
        if not sum(d):return 1.
        if len(state)<sum(d):return 0.
        v=state[-1];rest=state[:-1]
        probs=hit(d)[v] if v>=0 else P[~v]@hit(d)
        q=(1-probs.sum())*prob(rest,d)
        for i in np.where(probs>0)[0]:
            r=list(d);r[i]-=1
            q+=probs[i]*prob(rest,tuple(r))
        return q
    ans=0.
    for v,w in p.items():
        u=[]
        for i,k in enumerate(v):
            a=f[k];u+=[i]*a+[~i]*(k-a)
        ans+=w*prob(tuple(u),tuple(K))
    return ans
def pad(q,m): return np.r_[q,np.zeros(m-len(q))]
def test(name,P,U,r,Q):
    s=lib.restrict(P,U) if Q is None else Q
    p=law(s,r);y=law(P,r); B=(r-1) if type(r)==int else 1
    lo=[1.,1.]; hi=[0.,0.]; mins=[float("inf"),float("inf")]
    for bits in itertools.product((0,1),repeat=B):
        f=np.cumsum([0]+list(bits))
        for i,x in enumerate(U):
            a=single(s,p,i,f);b=single(P,y,x,f);d=b-pad(a,len(b))
            kind=int(bool(max(f)))
            lo[kind]=min(lo[kind],min(d));hi[kind]=max(hi[kind],max(d))
            mins[kind]=min(mins[kind],d.sum())
        a=[0]*len(U);a[0]=1;a[-1]=1
        b=np.zeros(len(P),int);b[U]=a
        v=fill(P,y,b,f)-fill(s,p,a,f)
        yield v,lo,hi,mins
if __name__=='__main__':
    for t in cases():
        vals=list(test(*t)); v,lo,hi,mins=vals[-1]
        print('%-11s min tail %+9.2g %+9.2g mean min %.8g %.8g 2 demands %.6g .. %.6g'%(t[0],*lo,*mins,min(x[0] for x in vals),max(x[0] for x in vals)),flush=True)
        assert min(lo+list(x[0] for x in vals))>=-1.e-10
    print('input one-site 1,2 credited zero',[fill(np.zeros((1,1)),lib.stab(np.zeros((1,1)),lib.B1(1,0),[h],hb=10),[1],[0,0]) for h in (1,2)])
