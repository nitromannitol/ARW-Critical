"""Rational comparison on one symmetric path, no numerical decisions."""
from itertools import product, combinations
from sympy import Matrix, Rational, ones, eye, diag, prod
def means(P):
    n=P.rows
    states=list(product((0,1),repeat=n))
    k=(eye(n)-P)*ones(n,1)
    roots=[(diag(*(1-2*v for v in s))-P).inv()*k for s in states]
    # H times the probability column equals the first basis vector.
    H=Matrix([[prod(z[i] for i in range(n) if s[i]) for s in states] for z in roots])
    f=H.inv()[:,0]
    assert sum(f)==1 and min(f)>=0
    return Matrix(states).T*f
def check(P):
    n=P.rows
    verts=range(n)
    sets=[z for i in range(1,n+1) for z in combinations(verts,i)]
    m={z:means(P.extract(z,z)) for z in sets}
    test=[]
    for A in sets:
        for B in sets:
            if set(A)<set(B):
                d=Matrix([m[B][B.index(a)] for a in A])-m[A]
                g=(eye(len(A))-P.extract(A,A)).T.inv()*d
                assert min(g)>=0
                if len(B)>1 and all(P[B[i],B[i+1]]>0 for i in range(len(B)-1)):
                    assert min(g)>0
                assert sum(d)>=0
                test.extend(list(g))
    print(len(test),'entries of M, negatives',sum(1 for x in test if x<0),
          'min positive',float(min(v for v in test if v>0)))
    return m[tuple(verts)]
Q=Matrix([[0,970,0,0],[970,0,16,0],[0,16,0,982],[0,0,982,0]])/1000
t=Rational(999,1000)
m=check(Q)
u=check(t*Q)
print('P means',[float(x) for x in m])
print('scaled means',[float(x) for x in u])
print('first site m(P)-m(tP)',(m-u)[0],float((m-u)[0]))
print('potential difference',[float(x) for x in (eye(4)-t*Q).T.inv()*(m-u)])
assert (m-u)[0]<0 and min((eye(4)-t*Q).T.inv()*(m-u))>0 and sum(m)>sum(u)
