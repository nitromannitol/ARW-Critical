"""Raw first-arrival path estimates, finitary bad-event conditioning and loop-erasure sums."""
from returns import *
from multires import trace
def det(P):return np.linalg.det(np.eye(len(P))-P)
def allpaths(P,a):
    def grow(q,w):
        i=q[-1]
        yield q,w
        for j in range(len(P)):
            if P[i,j] and j not in q:yield from grow(q+[j],w*P[i,j])
    yield from grow([a],1.)
def run(name,P,r):
    n=len(P);g=G(P);base=det(P)
    B,K,mu=rule(r);K=np.array(K);mu=np.array(mu)
    p=pi(P,r)
    # Test the mixed stationary height law using an explicit simulation of the good
    # conditioning at a prescribed finite path when feasible, else test via vacancy.
    maxerr=ratio=worst=0.
    for a in range(n):
        total=np.zeros(n);hitt=np.zeros(n)
        for T,w in allpaths(P,a):
            S=[i for i in range(n) if i not in T]
            b=T[-1]; co=det(restrict(P,S))/base
            total[b]+=co*w
            hitting=det(restrict(P,S))/det(restrict(P,[i for i in range(n) if i!=b]))
            hitt[b]+=hitting*w
            if len(T)==1:continue
            mask=T[:-1]
            # Direct test of raw bound if endpoints not conditioned on exterior.
            # Independently integrate one incoming chip's allowed arrows at each site.
            raw=1.;rel=1.
            for i,j in zip(T,T[1:]):
                aij=P[i,j]
                c=sum(mu[h]*K[h,k]*(1-(1-aij)**(1+h-k))
                      for h in range(B+1) for k in range(B+1) if K[h,k])
                raw*=c;rel*=c/aij
            assert rel<=1+1.e-11
            raw*=det(restrict(P,S+[b]))/base
            assert raw<=co*w*rel+1.e-11
            # Conditioning on good narrows this further. Test the elementary height part
            # of the same restriction against the stationary solver at every simple path.
            y=sum(val for z,val in p.items() if all(z[i]==0 for i in mask))
            vac=mu[0]**len(mask)*det(restrict(P,S+[b]))/base
            ratio=max(ratio,y/vac)
            assert y<=vac+1.e-10
        maxerr=max(maxerr,max(abs(total-g[a])))
        worst=max(worst,max(abs(hitt-g[a]/np.diag(g))))
    print(name,r,'Green %.3g hit %.3g vac/bound %.6g'%(maxerr,worst,ratio))
    assert max(maxerr,worst)<1.e-8
if __name__=='__main__':
    for name,P,U,r,Q in itertools.chain(allcases(),symmetric_edge_cases(),[('one',np.zeros((1,1)),[0],'SSM',np.zeros((1,1)))]):
        run(name,P,r);run(name+'-small',Q,r)
