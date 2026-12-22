import blocktransfer as bt
import sympy as S
G=bt.graph(3)
I={y:i for i,y in enumerate(G)}
N=len(I)
T=[S.zeros(N) for _ in range(2)]
for y,g in G.items():
    for (z,h),w in g.items():
        T[h][I[y],I[z]]=S.Integer(round(20*w))/20
A=sum(T,S.zeros(N))
z=S.Symbol('z')
print(list(I))
print(S.factor(A.charpoly(z).as_expr()))
f=(S.eye(N)-A+S.ones(N,N)) # instead compute polynomial principal factors
q=S.cancel(A.charpoly(z).as_expr()/(z-1)**2)
q=S.Poly(q,z)
a=q.eval(1)
b=q.diff().eval(1)
C=S.zeros(N)
for x in q.all_coeffs(): C=C*A+x*S.eye(N)
R=(A-S.eye(N))*C/a
D=C/a-b*R/a
v=S.ones(N,1)
u=S.eye(N)[0,:]
print('cyclic', (R**2).norm(), (R*D-R).norm())
print('uRv',u*R*v,u*D*v)
B=T[1]*T[0]*T[1]*T[1]
for k in [R,D]:
    for l in [R,D]:
        print('BD',u*k*B*l*v)
print('coefficients q(1+x)',S.Poly(q.as_expr().subs(z,1+z),z).all_coeffs())
print('factors',S.factor_list(q)[1])
print('sum',[(i,y,sum(A[i,j] for j in range(N))) for y,i in I.items()])
