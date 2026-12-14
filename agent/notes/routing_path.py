"""Rational example for the final paragraph of routing.tex, using SymPy.
Use only sites 1,...,5. A move to 0 has weight zero. The right exit has weight one.
"""
import sympy as sp
Q=sp.Rational
n=5
P=sp.Matrix(n,n,lambda i,j:Q(1,2) if abs(i-j)==1 else 0)
e=sp.Matrix(n,1,lambda i,j:Q(1,2) if i==n-1 else 0)
h=1<<n
A=[sp.zeros(h) for _ in range(n)]
for S in range(h):
    R=sp.diag(*[(S>>i)&1 for i in range(n)])
    L=(sp.eye(n)-R*P).inv()
    x=L*R*e
    t=L*(sp.eye(n)-R)
    for i in range(n):
        A[i][S,S]=x[i]
        for j in range(n):
            A[i][S,S|1<<j]+=t[i,j]
B=[sum((P[i,j]*A[j] for j in range(n)),e[i]*sp.eye(h)) for i in range(n)]
D=[2*a-b for a,b in zip(A,B)]
Y=sp.zeros(h)
Y[0,0]=1
for S in range(1,h):
    k=S.bit_length()-1
    Y[S,:]=Y[S^(1<<k),:]*D[k]
f=Y.inv()*sp.ones(h,1)
m=sp.zeros(1,h)
m[0,0]=1
for d in D:
    m=m*(Q(9,20)*sp.eye(h)+Q(11,20)*d)
v=[1-(m*a*f)[0] for a in [A[3],A[4],A[3]*A[4]]]
print(v, v[2]-v[1]-v[0])
