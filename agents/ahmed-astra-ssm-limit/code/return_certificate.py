import sympy as s, itertools
def zero(P):
    n=P.rows
    height=list(itertools.product([0,1],repeat=n))
    S=[s.diag(*[s.Integer(1-2*v) for v in h]) for h in height]
    def evals(z):
        k=(s.eye(n)-P)*s.ones(n,1)
        k[0]*=z
        roots=[(D-P).inv()*k for D in S]
        F=s.Matrix([[s.prod(r[i] for i,b in enumerate(h) if b) for h in height] for r in roots])
        return F, s.diag(*[r[0] for r in roots])
    F,_=evals(1)
    pi=F.inv()[:,0]
    F,D=evals(0)
    assert min(pi)>=0
    return sum(F.inv()*D*F*pi)
for (a,b,c,d) in [(4,90,8,85),(5,90,8,85),(4,90,9,90)]:
    P=s.Matrix([[0,a,0],[b,0,c],[0,d,0]])/100
    try:
        u=zero(P[:2,:2]);v=zero(P)
        print((a,b,c,d),u,v,v-u,float(v-u))
    except ValueError:print('singular')
