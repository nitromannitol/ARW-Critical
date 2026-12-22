"""Extra checks on the larger test family and the nested interval."""
from forced import *
def random_test(name,P,U,r,Q):
    s=lib.restrict(P,U) if Q is None else Q
    p=law(s,r);y=law(P,r);B=r-1 if type(r)==int else 1
    k=lib.chain([[0,1],[1,0]]) if r==2 else r
    if r==3:k=lib.chain([[0,1,0],[0,0,1],[1,0,0]])
    A=k[2];fs=[f for f in itertools.product(*[range(t+1) for t in range(B+1)]) if all(f[j]<=f[i]+1 for i,j in zip(*np.where(A>0)))]
    err=0.
    for f in fs:
        for i,x in enumerate(U):
            a=single(s,p,i,f);b=single(P,y,x,f)
            err=max(err,max(pad(a,len(b))-b))
    print(name,'credit functions',len(fs),'deficit',err,flush=True)
    assert err<1.e-10
if __name__=='__main__':
    for t in cases():random_test(*t)
    A=lib.path(11);Q=A[:-1,:-1]
    u=lib.run(Q,lib.SSM,hb=22);v=lib.run(A,lib.SSM,hb=22)
    F=lambda y:sum(w for z,w in y.items() if z[0] and z[1]+z[2])
    print('nested interval 10->11',F(u),F(v))
    for f in [[0,0],[0,1]]:
        a=single(Q,u,0,f);b=single(A,v,0,f)
        print('min tail change at 0',min(b-pad(a,len(b))))
