from mpmath import mp
import itertools,ast
mp.dps=70
def gradient(P,x,i,j):
 n=len(P); P=mp.matrix([[mp.mpf(str(a)) for a in l] for l in P])
 V=list(itertools.product([0,1],repeat=n));m=len(V)
 K=(mp.eye(n)-P)*mp.ones(n,1)
 F=mp.zeros(m);DF=mp.zeros(m)
 for k,z in enumerate(V):
    G=(mp.diag([1-2*b for b in z])-P)**(-1)
    u=G*K
    du=G[:,i]*(u[j]-1)
    for l,w in enumerate(V):
        F[k,l]=mp.fprod(u[a] for a in range(n) if w[a])
        DF[k,l]=mp.fsum(du[b]*mp.fprod(u[a] for a in range(n) if a!=b and w[a]) for b in range(n) if w[b])
 p=mp.lu_solve(F,mp.eye(m)[:,0])
 dp=mp.lu_solve(F,-DF*p)
 v=mp.fsum(p[k] for k,w in enumerate(V) if w[x])
 d=mp.fsum(dp[k] for k,w in enumerate(V) if w[x])
 U=(mp.eye(n)-P)**-1
 ref=U[j,x]*U[x,i]/U[x,x]
 return [mp.nstr(t,15) for t in (v,d,ref,max(d/v,-d/(1-v))/ref)]
if __name__=='__main__':
 for l in open('work/gradparam.txt'):
    if not l.startswith('possible symmetric'):continue
    P=ast.literal_eval(l[l.index('[['):])
    i=int(len(P)==5)
    print(gradient(P,len(P)-1,i,i),flush=True)
