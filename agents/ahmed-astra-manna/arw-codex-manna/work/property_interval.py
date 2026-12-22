"""Exact stationary SSM on two short intervals. Run from workspace root with
~/opt/anaconda3/bin/python3 -B work/property_interval.py.
Use first derivatives in the repeated rows of the character matrix."""
from itertools import product
import math, functools, operator
if not hasattr(math,'prod'):
    math.prod=lambda xs:functools.reduce(operator.mul,xs,1)
try:
    from gmpy2 import mpq as F
except ImportError:
    from fractions import Fraction as F
import certificate as cert
cert.F = F

def interval(n):
    p=[[F(int(abs(i-j)==1),2) for i in range(n)] for j in range(n)]
    h=list(product((0,1),repeat=n))
    rows=[]
    seen=set()
    for s in product((1,-1),repeat=n):
        mat=cert.identminus(p,s)
        z=tuple(cert.solve(mat,[u*(1-sum(r)) for u,r in zip(s,p)]))
        if z not in seen:
            seen.add(z)
            row=[F(1)]
            for i in range(n):
                row=[j for x in row for j in [x,x*z[i]]]
        else:
            assert z.count(0)==1
            v=cert.solve(mat,[int(x==0) for x in z])
            pairs=[(F(1),F(0))]
            for i in range(n):
                pairs=[j for x,dx in pairs for j in [(x,dx),(x*z[i],dx*z[i]+x*v[i])]]
            row=[dx for x,dx in pairs]
        rows.append(row)
    prob=cert.solve(rows,[1]+[0]*(len(h)-1))
    assert min(prob)>=0 and sum(prob)==1
    means=cert.vec(cert.tr(h),prob)
    print(n,len(seen),len(rows)-len(seen),'pivots',len(prob),'endpoint',means[0])
    print([float(x) for x in means])
    assert means==means[::-1]
    return means

if __name__=='__main__':
    a,b=interval(7),interval(8)
    assert 60328712<10**8*a[0]<60328713
    assert 60315934<10**8*b[0]<60315935
    assert a[1]<b[1]
