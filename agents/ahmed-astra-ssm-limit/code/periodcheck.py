from itertools import combinations, combinations_with_replacement
from sympy import zeros, eye, ones, Symbol, Poly, Rational as Q
I = [(0,)+a for a in combinations_with_replacement(range(4),3)]
T0, T1 = zeros(20), zeros(20)
for i,Y in enumerate(I):
    for W in combinations(range(6),3):
        A = [sum(k<2*j for k in W) for j in range(4)]
        for h,M in enumerate([T0,T1]):
            d = [2*j-Y[A[j]]-h for j in range(4)]
            if min(d[1:])<=0: continue
            Z = tuple(max(2*j-A[j] for j in range(4)
                          if d[j]<=k) for k in range(4))
            M[i,I.index(Z)] += Q(1,20)
T = T0+T1
B = T1*T0*T1*T1
x = Symbol('x')
q = Poly(x**6*(5*x-2)**4*(25*x**2-1)**2*
         (25*x**2-15*x+1)**2/5**12,x)
assert T.charpoly(x).as_expr() == (q*Poly((x-1)**2,x)).as_expr()
C = zeros(20)
for a in q.all_coeffs(): C = C*T+a*eye(20)
R = (T-eye(20))*C/q.eval(1)
D = (C-q.diff().eval(1)*R)/q.eval(1)
u,v = eye(20)[0,:],ones(20,1)
print([(u*K*B*L*v)[0] for K in (R,D) for L in (R,D)])
