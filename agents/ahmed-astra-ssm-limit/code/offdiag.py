from fractions import Fraction
from math import factorial
def choose(n,j):
    return factorial(n)//factorial(j)//factorial(n-j)
def diagonal(d,N):
    c=[1]*(N+1)
    for _ in range(1,d):
        c=[sum(choose(n,m)**2*c[m] for m in range(n+1)) for n in range(N+1)]
    return sum(Fraction((2*n+1)*choose(2*n,n)*c[n],(2*d)**(2*n)) for n in range(N+1))
for d,cap in [(5,181),(6,152)]:
    h=diagonal(d,36)
    print(d,float(h), h<Fraction(cap,100))
b=Fraction(3,4)
print('tail',float(2*b**37*(75/(1-b)+2*b/(1-b)**2)))
