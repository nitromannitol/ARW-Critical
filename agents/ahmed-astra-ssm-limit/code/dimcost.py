import math
def moments(d,n):
 # scaled counts for length 2n walks
 p=[1.]
 for k in range(n):
    p.append(1.)
 for j in range(2,d+1):
    old=p.copy()
    for k in range(1,n+1):
        t=0.
        for r in range(k+1):
            t+=old[r]*((math.factorial(k)//(math.factorial(r)*math.factorial(k-r)))*(j-1)**r/j**k)**2
        p[k]=t
 c=1.
 for k in range(n):
    c*=(2*k+1)/(2*k+2)
    p[k+1]*=c
 return p
for d in range(6,11):
 p=moments(d,230)
 print(d, [(round(sum((2*n+1)*n*v for n,v in enumerate(p[:k])),4),round(sum((2*n+1)*v for n,v in enumerate(p[:k])),4),round(sum(v for n,v in enumerate(p[:k])),4))for k in (2,3,6,16,64,230)])
