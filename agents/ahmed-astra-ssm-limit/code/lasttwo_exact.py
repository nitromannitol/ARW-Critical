from neonret_exact import *
def det4(A):
    a=A[0][1]*A[2][3]
    b=A[0][2]*A[1][3]
    c=A[0][3]*A[1][2]
    return a*a+b*b+c*c-2*(a*b+a*c+b*c)
def holes(P):
    n=len(P)
    states=list(product((0,1),repeat=n))
    k=[1-sum(r) for r in P]
    roots=[solve(l(P,s),k) for s in states]
    H=[[mul(z[i] for i in range(n) if s[i]) for s in states] for z in roots]
    p=solve(H,[1]+[0]*(len(states)-1))
    assert min(p)>=0 and sum(p)==1
    B=[[0 if i==j else p[states.index(tuple(int(u!=i and u!=j) for u in range(n)))] for j in range(n)] for i in range(n)]
    print('submatrix',[[float(x) for x in r] for r in B])
    print('det, det/sum by rows',float(det4(B)),float(det4(B)/mul(sum(r) for r in B)))
    return det4(B)
def path(a,b,c):
    return [[F(p,1000) for p in r] for r in [[0,a,0,0],[a,0,b,0],[0,b,0,c],[0,0,c,0]]]
for a,b,c in [(970,16,982),(974,22,946),(970,20,970),(970,25,970),(980,20,980),(900,100,900)]:
    print('path',a,b,c)
    holes(path(a,b,c))
assert holes(Q)>F(5,10**7)
assert holes(path(900,100,900))>F(3,10**7)
