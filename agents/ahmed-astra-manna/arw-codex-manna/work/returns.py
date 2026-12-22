from marks import *
def newexamples():
    for a in [1./8,1./5]:
        b=1-a
        P=np.array([[0,a,0,0],[b,0,a,0],[0,b,0,a],[a,0,0,0]])
        yield 'directed'+str(a),P,[0,1,2],'SSM',P[:3,:3]
        R=P[:3,:3].copy();R[2,0]=a
        yield 'edge'+str(a),R,[0,1,2],'SSM',P[:3,:3]
    R=np.array([[0,.5,0,0],[.1,0,.875,0],[0,.998,0,.002],[0,0,1,0]])
    yield 'reversible',R,[0,1,2],'SSM',R[:3,:3]
def allcases():
    yield from examples()
    for T,P,U,_ in list(nested())[1:]:yield T,P,U,'SSM',restrict(P,U)
    yield from newexamples()
def compare(p,q,h):
    h=np.clip(h,0,1)
    d=marks(p,h)-marks(q,h)
    tails=np.cumsum(d[::-1])[::-1][1:]
    return np.array([(mean(p)-mean(q))@h, min(tails),max(tails)])
def test(T,P,U,r,Q):
    print(T,r)
    V=list(range(len(P)))
    p=pi(P,r)
    if len(U)==len(P):
        for i in np.where((P-Q).sum(1)>0)[0]:
            R=P.copy();R[i]=Q[i]
            h=G(R)@(P-R).sum(1)
            print('row',i,'returned',compare(p,pi(R,r),h))
        return
    D=sorted(set(V)-set(U))
    c=P[np.ix_(U,D)].sum(1)
    h=G(Q)@c
    print('restriction',compare(lib.marg(p,U),pi(Q,r),h))
    R=P.copy();R[np.ix_(U,D)]=0
    hh=G(R)@(P-R).sum(1)
    print('all',compare(p,pi(R,r),hh))
    print('gap',(mean(lib.marg(p,U))-mean(pi(Q,r)))@G(Q))
if __name__=='__main__':
    for v in allcases():test(*v)
    print('one site SSM 0 to self-loop .5',compare(pi(np.array([[.5]])),pi(np.zeros((1,1))),np.array([.5])))
    R=E.copy();R[0]=Ep[0]
    for P,Q in [(R,E),(Ep,R),(Ep,E)]:
        print('two-site sequential first then second then combined',compare(pi(P),pi(Q),G(Q)@(P-Q).sum(1)))
    a=1/8
    T=np.array([[0,a,0,0],[1-a,0,a,0],[0,1-a,0,0],[0,0,0,0]])
    P=T.copy();P[0,3]=1-a;P[2,0]=a
    print('two destinations',compare(pi(P),pi(T),G(T)@(P-T).sum(1)))

def symmetric_edge_cases():
    for n,a in [(4,1./20),(5,1./12)]:
        Q=(1-a)*np.eye(n,k=-1)+a*np.eye(n,k=1)
        P=Q.copy();P[0,-1]=a*(a/(1-a))**(n-1);P[-1,0]=a
        yield 'closed-path'+str(n),P,list(range(n)),'SSM',Q
