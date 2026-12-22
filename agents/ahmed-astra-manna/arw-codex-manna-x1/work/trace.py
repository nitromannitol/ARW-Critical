from test import *
import scipy.sparse as sp, scipy.sparse.linalg as spla
from collections import defaultdict
import itertools
def trace(p,S):
    W=sorted(set(range(len(p)))-set(S))
    return p[np.ix_(S,S)]+p[np.ix_(S,W)]@G(p[np.ix_(W,W)])@p[np.ix_(W,S)]
def padded(x,S,w,n):
    y={}
    for h,prob in x.items():
        a=np.full(n,w,dtype=int);a[S]=h;y[tuple(a)]=prob
    return y
def solve(p,k,T,init,additional=False):
    # split one pending departure at a time. init[i] is a distribution over states (stable heights,pending).
    n=len(p); B=(k or 2)-1
    states=[];index={};rows=[];cols=[];weights=[];absorb=[];tr=[];out=[]
    def sid(s):
        if s not in index:
            index[s]=len(states);states.append(s)
        return index[s]
    start=[[(sid((tuple(h),tuple(v))),w) for h,v,w in li] for li in init]
    rl=rule('thr',a=k) if k else rule('ARW')
    K=rl[1]
    for r,(h,v) in enumerate(states):
        if sum(v)==0:absorb.append(r);out.append(h);continue
        tr.append(r);i=next(l for l in range(n) if v[l]>0)
        u=list(v);u[i]-=1
        def put(s,w):
            if w>1e-14:rows.append(r);cols.append(sid(s));weights.append(w)
        put((h,tuple(u)),1.-p[i].sum())
        for j in np.nonzero(p[i])[0]:
            for b,t in (enumerate(K[h[j]]) if j in T else [(0,1)]):
                if t:
                    f=list(h);f[j]=b
                    e=u.copy();e[j]+=h[j]+1-b
                    put((tuple(f),tuple(e)),p[i,j]*t)
    M=sp.csr_matrix((weights,(rows,cols)),shape=(len(states),len(states)))
    F=np.eye(len(out))
    def response(f):
        y=np.empty((len(states),f.shape[1]))
        y[absorb]=f
        if tr:
            lu=spla.splu((sp.eye(len(tr))-M[tr][:,tr]).tocsc())
            for a in range(0,len(out),16):
                y[np.ix_(tr,list(range(a,min(a+16,len(out)))) )]=lu.solve(M[tr][:,absorb]@f[:,a:a+16])
        return np.array([sum(w*y[s] for s,w in dist) for dist in start])
    return out,response(F)
def test(p,k,S):
    n=len(p);W=sorted(set(range(n))-set(S));B=(k or 2)-1
    y=law(p,k);x=law(trace(p,S),k) if S else {():1.}
    def release(h):
        f=np.array(h);f[W]=0
        return [(f,h-f,1)]
    def insert(h):
        for r in itertools.product(range(B+1),repeat=len(W)):
            f=np.array(h);f[W]=r
            yield f,h-f,(B+1.)**(-len(W))
    err=0.
    for upper,lower,T,fn in [(y,padded(x,S,0,n),S,release),(padded(x,S,B,n),y,list(range(n)),insert)]:
        out,r=solve(p,k,T,[list(fn(h)) for h in upper])
        dif=np.array(list(upper.values()))@r-[lower.get(g,0) for g in out]
        u=np.array(list(upper))
        cond=(u-r@np.array(out))@G(p)
        bad=np.where(u.sum(1)[:,None]<np.array(out).sum(1),r,0.)
        err=max(err,np.max(abs(dif)),np.max(abs(1-r.sum(1))),-cond.min(),bad.max())
    gaps=mn(y).sum()-mn(x).sum()
    return len(W)*B,gaps,err
if __name__=='__main__':
    for name,p,S,k,t in tests():
        print(name)
        if t is None:print(test(p,k,S))
        else:
            for r in (p,t):
                print(test(r,k,list(range(len(r)-1))))
        if name in ('interval','nested4','nested5'):
            print('nested',test(trace(p,S),k,[np.argmin(mn(lib.marg(law(p,k),S))-mn(law(pair(p,S,t),k)))]))
    print('singleton',test(np.zeros((1,1)),2,[]))
