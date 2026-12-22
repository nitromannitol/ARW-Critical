"""Domain monotonicity for totals of independent ARW slots with common routing."""
from returns import *
def check(case,P,U,r,Q):
    B=2 if len(P)<=5 else 1
    K=np.zeros((B+1,B+1))
    for x in range(B+1):
        if x<B:K[x,x+1]=.35*(B-x)/B
        if x>0:K[x,x-1]=.45*x/B
        K[x,x]=1-K[x].sum()
    a=lib.run(Q,lib.chain(K),hb=20)
    b=lib.marg(lib.run(P,lib.chain(K),hb=20),U)
    err=lib.dominated(a,b)
    print(case,'capacity',B,'order deficit',err,flush=True)
    assert err<1.e-10
if __name__=='__main__':
    for x in itertools.chain(allcases(),symmetric_edge_cases()):check(*x)
    check('one',np.zeros((1,1)),[0],'SSM',np.zeros((1,1)))
