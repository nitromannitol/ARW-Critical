from splitref import *
N=11
fs=[np.ones(1)]+[ref(n)for n in range(1,N+1)]
qs=[np.ones(1)]+[law(n)/(n+1) for n in range(1,N+1)]
for n in range(2,N+1):
    for l in [1,2,3,N]:
        if n+l>N and l!=N:continue
        m=min(N,n+l)
        for kind,F in enumerate([qs,fs]):
            best=(-1,None)
            for j in range(0 if kind==0 else 1,n):
                t=n-j
                A=pad(F[n],j,0)-pad(fs[m],0,m-t)
                v,B=flow(A)
                if v>best[0]:best=(v,(j,B))
            print(n,m,kind,best,flush=True)
