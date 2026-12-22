import sympy as s, itertools
def mean0(P,z):
    n=P.rows
    heights=list(itertools.product([0,1],repeat=n))
    k=(s.eye(n)-P)*s.ones(n,1)
    F=s.zeros(2**n)
    for i,U in enumerate(heights):
        D=s.diag(*[z if j==0 and b else s.Integer(1-2*b) for j,b in enumerate(U)])
        H=(s.eye(n)-D*P).inv()*D*k
        t=k+P*H
        v=[(1-2*b)*a for b,a in zip(U,t)]
        for j,h in enumerate(heights):
            F[i,j]=s.prod(v[l] for l,b in enumerate(h) if b)
    pi=F.inv(method="GE")[:,0]
    assert min(pi)>0 and sum(pi)==1
    return sum(w for w,h in zip(pi,heights) if h[0])
P=s.Matrix([[0,15,0,0],[96,0,4,0],[0,90,0,8],[0,0,85,0]])/100
for z in [s.Integer(0),s.Rational(1,2)]:
    a=mean0(P[:3,:3],z)
    b=mean0(P,z)
    print(z,a,b,b-a,float(b-a))
