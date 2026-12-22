"""Independent ordinary walks, two demands, joint common exit counts.
Two exit colours according to parity of the killing row."""
from forced import *
from collections import defaultdict
def joint(P,p,k,credit,c):
    n=len(P)
    @lru_cache(None)
    def boundary(d):
        stop=np.array(d)>0
        T=P.copy();T[stop]=0.
        R=np.zeros((n,n+3))
        for i in range(n):
            if stop[i]: R[i,i]=1
            else:
                R[i,n+i%2]=c[i];R[i,n+2]=max(0,1-P[i].sum()-c[i])
        H=G(T)@R
        # forced first step
        return H,P@H+(R*(~stop[:,None]))+np.array([[0]*n+[float(i%2==0)*c[i],float(i%2==1)*c[i],max(0.,1-P[i].sum()-c[i])] if stop[i] else [0]*(n+3) for i in range(n)])
    @lru_cache(None)
    def rec(state,d):
        if sum(d)>len(state): return {}
        if not state:return {(0,0):1.}
        i=state[-1];D=defaultdict(float)
        H=boundary(d)
        for j,v in enumerate(H[int(i<0)][~i if i<0 else i]):
            if v<=1e-17:continue
            w=list(d)
            if j<n:w[j]-=1
            for pair,x in rec(state[:-1],tuple(w)).items():
                D[pair[0]+(j==n),pair[1]+(j==n+1)]+=v*x
        return D
    out=defaultdict(float)
    for eta,w in p.items():
        s=[]
        for i,l in enumerate(eta):
            a=credit[l];s+=[i]*a+[~i]*(l-a)
        for z,v in rec(tuple(s),tuple(k)).items():out[z]+=v*w
    out[-1,-1]=max(0.,1-sum(out.values()))
    return dict(out)
def verify(t):
    name,P,U,r,Q=t
    s=lib.restrict(P,U) if Q is None else Q
    p=law(s,r);y=law(P,r);B=r-1 if type(r)==int else 1
    c=np.maximum(0.,1-P.sum(1));cs=c[U]
    m=0.;w=0.;err=0.
    for bits in itertools.product([0,1],repeat=B):
        f=np.cumsum([0]+list(bits))
        for k1,k2 in [(1,1),(0,0),(1,0)]:
            a=np.zeros(len(U),int);a[0]=k1;a[-1]=k2
            b=np.zeros(len(P),int);b[U]=a
            # parity of original labels must agree on U
            assert len(set((x-i)%2 for i,x in enumerate(U)))==1
            u=joint(s,p,a,f,cs);v=joint(P,y,b,f,c)
            if U[0]%2:v={(j,i):z for (i,j),z in v.items()}
            err=max(err,abs(1-sum(u.values())),abs(1-sum(v.values())),abs(1-u[-1,-1]-fill(s,p,a,f)),abs(1-v[-1,-1]-fill(P,y,b,f)))
            m=max(m,lib.dominated(u,v))
            w=max(w,u[-1,-1]-v[-1,-1])
    mm=mean(y)@G(P);ms=mean(p)@G(s)
    for i,x in enumerate(U):
        lo=sum(max(0.,sum(w for z,w in y.items() if z[x]>=j)-sum(w for z,w in p.items() if z[i]>=j)) for j in range(1,B+1))
        assert mm[x]>=ms[i]+lo-1e-10
    print('%-11s Strassen %.3g error %.3g max success gap %.9g'%(name,m,err,w),flush=True)
    assert max(m,err)<1e-10
if __name__=='__main__':
    for t in cases():verify(t)
