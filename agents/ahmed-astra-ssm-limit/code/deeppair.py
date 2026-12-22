import random
from itertools import product
random.seed(12345)
def trials(n,k,N):
 # use alternating tail sends one jump each at all sites per pair
 rang=list(product(range(3),repeat=k))
 def z(a):
  return tuple(sum(a[l:]) for l in range(k))+(0,)
 choices=list(map(z,rang));zero=z((0,)*k)
 def good(A,b,verbose=False):
  A=(zero,)+A+(zero,)
  v=[0]+[k+100*n*n]*(n)+[0]
  for count in range(10000):
   y=[0]+[max(0,(b[j-1]+2*v[j+1]-
    (A[j-1][v[j-1]] if v[j-1]<k else k-v[j-1])+
    (A[j+1][v[j+1]] if v[j+1]<k else k-v[j+1]))//2)
     for j in range(1,n+1)]+[0]
   if v==y:
    if verbose: print('stable',v)
    return not any(v)
   v=y
  raise Exception()
 def bits(A,b):
  A=(zero,)+A+(zero,)
  return tuple(b[j-1]-A[j-1][0]+A[j+1][0] for j in range(1,n+1))
 for _ in range(N):
  A=tuple(random.choice(choices) for j in range(n)); eps=tuple(random.randrange(2) for j in range(n))
  b=tuple(x-y for x,y in zip(eps,bits(A,[0]*n)))
  if not good(A,b):continue
  B=list(A)
  for j in random.sample(range(n),2):
   for tries in range(20):
    B[j]=random.choice(choices)
    if set(bits(tuple(B),b))<={0,1}:break
   else:B[j]=A[j]
  B=tuple(B)
  if not good(B,b):continue
  for f in (max,min):
   M=tuple(tuple(map(f,a,c)) for a,c in zip(A,B))
   if not good(M,b):
    print('counter',n,k,f,b,A,eps,B,bits(B,b),M,bits(M,b))
    for p in [A,B,M]:good(p,b,True)
    return True
 print('passed',n,k,N)
 return False
if __name__=='__main__':
 for n in range(3,10):
  if trials(n,2,3000): break
