import sympy as s, itertools
def eta(n):
    return list(itertools.product([0,1],repeat=n))
def evals(P):
    n=P.rows
    H=eta(n)
    signs=[s.diag(*[s.Integer(1-2*v) for v in h]) for h in H]
    k=(s.eye(n)-P)*s.ones(n,1)
    roots=[(D-P).inv()*k for D in signs]
    F=s.Matrix([[s.prod(r[i] for i,b in enumerate(h)if b) for h in H]for r in roots])
    return H,roots,F.inv(),F
def comp(P,U):
    H,r,L,F=evals(P);V=L[:,0]
    Q=P.extract(U,U)
    W,R,M,K=evals(Q)
    G=(s.eye(Q.rows)-Q).inv()
    T=s.zeros(len(W),1)
    for j,x in enumerate(H):
        T[W.index(tuple(x[i]for i in U))]+=V[j]
    D=s.zeros(len(U),len(U))
    for i in range(len(U)):
        Z=M*s.diag(*[r[i]for r in R])*K*T
        D[i,:]=(T-Z).T*s.Matrix(W)*G
    return D
for A in [[[0,5,94],[0,39,41],[90,0,2]],[[0,5,94],[0,0,50],[90,0,0]],[[0,5,94],[0,0,90],[90,0,0]],[[0,4,95],[1,40,40],[90,0,2]]]:
    P=s.Matrix(A)/100
    D=comp(P,[0,2])
    print(P,D[1,1],float(D[1,1]))
