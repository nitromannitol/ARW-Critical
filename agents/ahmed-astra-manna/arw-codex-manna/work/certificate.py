"""Exact rational certificates, using only standard Python. Run python3 -B work/certificate.py."""
from fractions import Fraction as F
from itertools import product
from math import prod
def tr(A):return list(map(list,zip(*A)))
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def vec(A,y):return [dot(x,y) for x in A]
def diff(v,w):return [x-y for x,y in zip(v,w)]
def solve(A,y):
    n=len(y);m=[list(map(F,r))+[F(t)] for r,t in zip(A,y)]
    for k in range(n):
        j=next(i for i in range(k,n) if m[i][k])
        m[j],m[k]=m[k],m[j]
        m[k]=[x/m[k][k] for x in m[k]]
        for i in range(n):
            if i!=k and m[i][k]:
                m[i]=diff(m[i],[m[i][k]*x for x in m[k]])
    x=[r[-1] for r in m]
    assert vec(A,x)==y
    return x
def identminus(P,s=None):
    if s is None:s=[1]*len(P)
    return [[int(i==j)-s[i]*v for j,v in enumerate(r)] for i,r in enumerate(P)]
def stationary(P,pert=None,law=False):
    n=len(P);hs=list(product((0,1),repeat=n))
    R=[];dR=[]
    for s in product((1,-1),repeat=n):
        M=identminus(P,s)
        z=solve(M,[x*(1-sum(r)) for x,r in zip(s,P)])
        R.append([prod(z[i] for i,h in enumerate(row) if h) for row in hs])
        if pert is None:continue
        i,j=pert
        dz=solve(M,[s[i]*(z[j]-1)*int(k==i) for k in range(n)])
        dR.append([sum(dz[k]*prod(z[l] for l in range(n) if l!=k and row[l]) for k in range(n) if row[k]) for row in hs])
    p=solve(R,[1]+[0]*(len(hs)-1))
    assert min(p)>=0
    if law:return p
    if pert is None:return vec(tr(hs),p)
    dp=solve(R,[-x for x in vec(dR,p)])
    return vec(tr(hs),dp)
def fmt(v):return ' '.join(str(x) for x in v)+'\n   '+str([float(x) for x in v])
def example(a):
    b=1-a
    P=[[0,a,0,0],[b,0,a,0],[0,b,0,a],[a,0,0,0]]
    Q=[row[:3] for row in P[:3]]
    R=[row[:] for row in Q];R[2][0]=a
    m=stationary(Q)
    print('a =',a,'small mean',fmt(m))
    for name,H in [('domain',P),('edge',R),('derivative',None)]:
        v=diff(stationary(H)[:3],m) if H else stationary(Q,(2,0))
        gap=solve(tr(identminus(Q)),v)
        print(name,'delta',fmt(v),'\n   potential',fmt(gap),'\n   total',sum(v),float(sum(v)))
        if H is None: print('   Cov(J_2,H(0,0))',-a*gap[0],float(-a*gap[0]))
        if a==F(1,8):
            lo,hi={'domain':(-34,-61),'edge':(-299,-521),'derivative':(-3121,-5005)}[name]
            assert lo < 10**6*sum(v) < lo+1 and hi < 10**6*gap[0] < hi+1
            if H is None: assert -a*gap[0]==F(31199905547,49870092480000)
        if a==F(1,5):assert gap[0]<0

def reversible():
    P=[[0,F(1,2),0,0],[F(1,10),0,F(7,8),0],[0,F(499,500),0,F(1,500)],[0,0,1,0]]
    Q=[r[:3] for r in P[:3]]
    p=stationary(P,law=True);q=stationary(Q,law=True)
    d=sum(p[:2])-q[0]
    print('Reversible path empty U, smaller/larger',fmt([q[0],sum(p[:2])]))
    print('difference',d,float(d))
    assert 31239<d*10**10<31240
    gap=solve(tr(identminus(Q)),diff(stationary(P)[:3],stationary(Q)))
    assert all(v<g*10000<v+1 for g,v in zip(gap,[45,461,446]))
    print('M for reversible',fmt(gap))

if __name__=='__main__':
    example(F(1,8))
    example(F(1,5))
    reversible()
