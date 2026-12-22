from returns import *
def hit(P,U,target):
    h=np.ones(len(P))
    S=sorted(set(range(len(P)))-set(target))
    if len(S):h[S]=G(restrict(P,S))@P[np.ix_(S,target)].sum(axis=1)
    return np.clip(h[U],0,1)
def compare2(p,q,g,h):
    d=marks(p,g)-marks(q,h)
    t=d[::-1].cumsum()[:-1]
    return np.array([sum(t),min(t),max(t)])
def check(T,P,U,r,Q):
    p=pi(P,r);q=pi(Q,r);u=lib.marg(p,U)
    a,b,c=[],[],[]
    for i,x in enumerate(U):
        h=hit(Q,list(range(len(Q))),[i]);g=hit(P,list(range(len(P))),[x])
        a.append(compare2(u,q,g[U],h))
        t=marks(p,g);s=marks(q,h)
        d=t-np.pad(s,(0,len(t)-len(s)),'constant')
        y=d[::-1].cumsum()[:-1]
        b.append((sum(y),min(y)))
        c.append((mean(p)@G(P))[x]-(mean(q)@G(Q))[i])
    print(T,r,'restricted, full and G min',np.min(a,axis=0)[:2],np.min(b,axis=0),min(c))
if __name__=='__main__':
    for ex in itertools.chain(allcases(),symmetric_edge_cases()):check(*ex)
    check('one',np.array([[.5]]),[0],'SSM',np.zeros((1,1)))
