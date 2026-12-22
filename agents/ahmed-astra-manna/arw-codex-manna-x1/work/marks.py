from test import *
from trace import trace
def conv(a,b):
    z={}
    for x,p in a.items():
        for y,q in b.items():
            t=tuple(i+j for i,j in zip(x,y))
            z[t]=z.get(t,0.)+p*q
    return z
def exits(l,p,C):
    h=G(p)@C;d=h.shape[1];m=(0,)*d;one={m:1.}
    ch=[{m:max(0.,1.-r.sum()),**{tuple(s):v for s,v in zip(np.eye(d,dtype=int),r) if v>1.e-14}} for r in h]
    z={}
    for x,t in l.items():
        a=one
        for i,n in enumerate(x):
            for _ in range(n):a=conv(a,ch[i])
        for y,q in a.items():z[y]=z.get(y,0.)+t*q
    return z
def run(p,S,k,q):
    W=sorted(set(range(len(p)))-set(S));r=trace(p,S)
    # give each direct sink in S a separate color, reserving none at other sites
    a=1.-p.sum(1)[S]
    C=np.diag(a)[:,a>1.e-12]
    if C.shape[1]==0:return 'no shared sink'
    B=np.zeros((len(p),C.shape[1]));B[S]=C
    base=exits(law(q,k),q,C)
    top=exits(law(p,k),p,B)
    tr=exits(law(r,k),r,C)
    pad={tuple(0 for j in range(len(p))):1.}
    for j in W:
        delta={tuple((i==j)*v for i in range(len(p))):1./(k or 2) for v in range(k or 2)}
        pad=conv(pad,delta)
    bonus=exits(pad,p,B)
    maxb=exits({tuple(int(j in W)*((k or 2)-1) for j in range(len(p))):1.},p,B)
    D=lib.dominated
    return np.round([D(conv(base,bonus),top),D(conv(tr,bonus),top),D(top,conv(tr,maxb))],15),min((mn(law(p,k))-mn(pad))@G(p)[:,S]-mn(law(q,k))@G(q))
if __name__=='__main__':
    for name,p,S,k,t in tests():
        print(name,run(p,S,k,pair(p,S,t)))
        if name in ('interval','nested4','nested5'):
            v=[S[np.argmin(mn(lib.marg(law(p,k),S))-mn(law(pair(p,S,t),k)))]]
            print('nested',v,run(p,v,k,lib.restrict(p,v)))
