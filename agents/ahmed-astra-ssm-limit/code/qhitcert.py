import sympy as s, itertools
t=s.Symbol("t")
P=t*s.Matrix([[0,1,0],[1,0,1],[0,1,0]])/2
H=list(itertools.product([0,1],repeat=3))
k=(s.eye(3)-P)*s.ones(3,1)
def root(h):
    return (s.diag(*[1-2*b for b in h])-P).inv()*k
F=s.Matrix([[s.prod(r[i] for i,b in enumerate(h)if b) for h in H]for r in map(root,H)])
p=s.Matrix([26,49,94,147,49,104,147,168])/784
print(F.subs(t,0).det())
for h in H:print(h,[s.cancel(z) for z in root(h)])
q2=s.Rational(4,5)*sum(w for w,(a,b,c) in zip(p,H) if b)
q3=sum((s.Rational(47,75) if b else s.Rational(1,5))*w for w,(a,b,c) in zip(p,H) if c)
print(q2,q3,q2/2-q3)
G=F.applyfunc(s.cancel)
B=G.subs(t,1)
for i,j in [(3,1),(6,4)]:
    assert B[i,:]==B[j,:]
    B[i,:]=(G[i,:]-G[j,:]).diff(t).subs(t,1)
print(B.det(),B*p)
