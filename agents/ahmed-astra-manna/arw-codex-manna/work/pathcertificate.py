"""Rational upper certificate for the SSM path transfer in d>=2.
No floating point in the bounds. Increments use ceil at denominator 2^24.
Rows indexed by a>=1,l>=0 and columns by k>=1,b>=0. m=a+b.
"""
import math
from functools import lru_cache
L=48
S=2**24
@lru_cache(maxsize=None)
def numerator(n,k,l,band):
    u=k+l
    if u>n or n==0:return 0
    if band==2:i,j=1,4
    elif u==1:return n*2**(L+1)*S  # p=0, n odds post-correction
    elif 3*(u-1)>=n-1:i,j=1,6
    else:i,j=u-1,2*(n-1)
    v=math.comb(n,k)*math.comb(n-k,l)*i**(u-1)*(j-2*i)**(n-u)
    return (v*2**(L+u)*S+j**(n-1)-1)//j**(n-1)
def coeff(m,k,l,band):
    n=m//2*2;r=(m+1)//2*2
    h=numerator(n,k,l,band)
    if k+l>=2:
        z=numerator(r,k,l,band)
        h+=(z*(k+l)*(k+l-1)+r*(r-1)-1)//(r*(r-1))
    return (h+2**(L+m+1)-1)//2**(L+m+1)
def check(band):
    # Include indices a,k=1,...,48 and l,b=0,...,47. m>=48 is covered by the tail.
    rows=[]
    for a in range(1,L+1):
        for l in range(L):
            row=[]
            for m in range(a,L):
                for k in range(1,m+2-l):
                    z=coeff(m,k,l,band)
                    if z:row.append(((k-1)*L+m-a,z))
            rows.append(row)
    def mul(v):
        return [sum(z*v[j] for j,z in row) for row in rows]
    # Integers in units of 1/1024
    v=[1024]*len(rows)
    for it in range(64):
        v=[1024+(z+S-1)//S for z in mul(v)]
    w=mul(v)
    assert min(v)>=1024 and max(v)<=64*1024
    gap=min(a*S-b for a,b in zip(v,w))
    assert gap>=512*S
    # exact sum from L of 2(m+1)(3/4)^m times 64 is <1/4
    assert 4*64*8*(L+4)*3**L<4**L
    print(band,'max v/1024',max(v),'/ 1024 min gap',gap,'/',1024*S,flush=True)
if __name__=='__main__':check(2);check(3)
