"""Check an exact lower estimate for the probability of a two-site reverse witness.
For SSM/threshold and ARW the first backward emission has mean one.
Crossings at sites in the small domain are interpreted as killing."""
from boxes import *
def backat(p,r):
    if r=='ARW': return (1-(1-.5*p)**2)
    b=2 if r=='SSM' else 3
    return (1-(1-p)**b)/b
def test(T,P,U,r,Q):
    n=len(P); m=mean(pi(P,r));g=G(P)
    err=[];raw=[];over=[];lead=[]
    for i in range(n):
        V=[v for v in range(n) if v!=i]
        R=G(restrict(P,V))
        # For each pair the second endpoint's occupation measure gives a lower bound
        # on reciprocal witnesses conditional on its deleted-domain good event.
        p=1-1./g[i,i]; z=P[i,i]
        pair=np.array([backat(P[i,j],r)*backat(P[j,i],r) for j in V])
        B=(2 if r=='thr3' else 1)
        hit=(1.-(1.-P[i,V])**(1+B))
        un=(1.-(1.-P[V,i])**(1+B))
        m0=pair.sum()
        loss=np.dot(hit,un*(np.diag(R)-1))
        inter=sum(B*(B+1)*P[i,V[x]]*P[i,V[y]]*un[x]*un[y]*np.linalg.det(R[np.ix_([x,y],[x,y])]) for x in range(len(V)) for y in range(x))
        err.append(m0-loss-inter-p)
        raw.append(m0)
        over.append(p-m0)
        coef={'SSM':.5,'thr3':1.,'ARW':.25}[r]
        lead.append(m[i]-{'SSM':.5,'thr3':1.,'ARW':.5}[r]-coef*(P[i,:]@P[:,i]))
    print(T,r,'bound error %.6g max hit residual %.6g largest leading error %.6g'%(max(err),max(over),max(abs(x) for x in lead)),flush=True)
    assert max(err)<1.e-9
if __name__=='__main__':
    for row in itertools.chain(allcases(),symmetric_edge_cases()):test(*row)
    test('one',np.zeros((1,1)),[0],'SSM',np.zeros((1,1)))
    for d in [2,3,5,10,20,40]:
        A=path(7)/d
        test('7sites in %dd'%d,A,[],'SSM',None)
