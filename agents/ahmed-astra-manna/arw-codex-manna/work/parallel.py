"""Exact finite sums for transporting a whole packet along a simple path.
For any positive i -> j -> k with return j -> i the raw transfer
is killed on the ready two-cycle."""
from returns import *
from functools import lru_cache
from scipy.special import comb
def sums(r,p,h,q):
    B,K,m=rule(r);K=np.asarray(K);m=np.asarray(m)
    # conditional distribution of (r(1),r(t)) by the height at -t,-1,0
    a=sum(m[u]*K[u,v] for u in range(B+1) for v in range(u))
    s=p*q;d=s-s*s;z=a*a*p*h*q
    c=q*q*(p+p*p*B*B)+(q+q*q*B*B)*p
    eps=z*d/(1+c*c);delta=eps*d/(2*(1+eps)*s) if s else 0
    W=lambda t:t+eps*t*t
    def binom(n,j,p):return comb(n,j)*p**j*(1-p)**(n-j)
    @lru_cache(maxsize=None)
    def mass(t):
        M=np.linalg.matrix_power(K,t-1)
        forit=itertools.product(range(B+1),repeat=3)
        return [(1+j-k,t+i-k,m[i]*M[i,j]*K[j,k]) for i,j,k in forit if m[i]*M[i,j]*K[j,k]>0]
    @lru_cache(maxsize=None)
    def second(n,first):
        if not n:return 0.
        total=0.
        for v,w,t in mass(n):
            # To avoid return if the first site used a ready arrow,
            # each of the v slots may go forward or to neither.
            for i in range(v+1):
                x=comb(v,i)*q**i*max(0.,1.-q-h*int(first))**(v-i)
                total+=t*x*sum(binom(w-v,j,q)*W(i+j) for j in range(w-v+1))
        return total
    best=0.
    for t in range(1,11):
        u=0.
        for v,w,b in mass(t):
            for i in range(v+1):
                u+=b*binom(v,i,p)*sum(binom(w-v,j,p)*second(i+j,i>0) for j in range(w-v+1))
        best=max(best,u/(s*W(t)))
    assert best<=1-delta+1.e-10,(best,delta)
    return best,delta
def test(name,P,r):
    vals=[sums(r,P[i,j],P[j,i],P[j,l]) for i,j,l in itertools.permutations(range(len(P)),3) if P[i,j]*P[j,l]]
    print(name,r,len(vals),'max ratio %.9g max diff %.4g'%(max([v for v,d in vals] or [0]),max([v-1+d for v,d in vals] or [0])))
if __name__=='__main__':
    for name,P,U,r,Q in itertools.chain(allcases(),symmetric_edge_cases(),[('one',np.zeros((1,1)),[0],'SSM',np.zeros((1,1)))]):
        test(name,P,r);test(name+'-small',Q,r)
    for d in [1,2,3,4,5,10]:
        print('lattice',d,sums('SSM',*[1./(2*d)]*3))
