from test import *
from trace import solve,trace
def flow(p,k,x):
    S=[i for i in range(len(p)) if i!=x]
    M=k or 2
    pl=law(p,k)
    s=trace(p,S)
    q=law(s,k) if S else {():1.}
    v=np.array(list(q.values()))
    idx={h:i for i,h in enumerate(q)}
    slices=np.zeros((M,len(q)))
    for h,w in pl.items():slices[h[x],idx[tuple(h[i] for i in S)]]+=w
    def initial(h):
        a=np.zeros(len(p),int);a[S]=h
        return [(a,np.eye(len(p),dtype=int)[x],1.)]
    out,A=solve(p,k,S,[initial(h) for h in q])
    T=np.zeros((len(q),len(q)))
    for i,z in enumerate(out):T[:,idx[tuple(z[j] for j in S)]]=A[:,i]
    return check(slices,T,v,np.full(M,1./M),s)
def check(slices,T,v,mu,s):
    M,n=slices.shape
    Gs=G(s)
    error=max(abs(v-v@T))
    surplus=np.zeros_like(v);m=1.;excess=0.
    for h in reversed(range(M)):
        surplus=slices[h]+surplus@T-v*mu[h]
        if h>0:
            m=min(m,min(surplus))
            excess+=surplus.sum()
    return m,max(error,max(abs(surplus))),excess
if __name__=='__main__':
    for name,p,S,k,t in tests():
        for mat in ([t,p] if t is not None else [p]):
            for x in ([len(p)-1] if t is not None else sorted(set(range(len(p)))-set(S))):
                print(name,x,flow(mat,k,x))
        if name in ('nested4','nested5','interval'):
            print(name,'nested',flow(trace(p,S),k,len(S)-1))
    print('one-site',flow(np.zeros((1,1)),2,0))
