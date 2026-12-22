from mpmath import mp, matrix
from itertools import product
import ast
mp.dps=65
def paris(P,w):
 n=P.rows
 X=list(product([0,1], repeat=n))
 G=(mp.eye(n)-P)**-1
 k=(mp.eye(n)-P)*mp.ones(n,1)
 GS=[(mp.diag([1-2*r for r in x])-P)**-1 for x in X]
 v=[A*k for A in GS]
 z=[A*(k-2*w) for A in GS]
 F=matrix([[mp.fprod(r[i] for i,e in enumerate(x) if e) for x in X] for r in v])
 T=matrix([[mp.fprod(r[i] for i,e in enumerate(x) if e) for x in X] for r in z])
 pi=mp.lu_solve(F,matrix([1]+[0]*(len(X)-1)))
 y=mp.lu_solve(T.T,mp.ones(len(X),1))
 h=T*pi
 E=matrix(n,1)
 for a in range(len(X)):E+=z[a]*y[a]*h[a]
 m=G*w
 return m,(m-(mp.ones(n,1)-E)/2)/2
for l in open('work/floorsearch.txt'):
 if not l.startswith('bad'):continue
 l=l[l.find('('):]
 _,i,j,x,_,_,_,w=ast.literal_eval(l[:l.find(')')+1])
 P=matrix(ast.literal_eval(l[l.find(')')+1:].strip()))
 h=mp.mpf('1e-5')
 m,U=paris(P,matrix(w))
 P[i,j]+=h
 M,V=paris(P,matrix(w))
 print(x,float(U[x]),float((V[x]-U[x])/h),float((M[x]-m[x])/h))
