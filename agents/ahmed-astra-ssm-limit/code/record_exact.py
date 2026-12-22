from sympy import Matrix, Rational as Q,eye,zeros
from itertools import product
# Weighted addition kernel with variables z = boundary exits for tiny interval
def kernel(n):
 states=list(product(range(2),repeat=n))
 ix={x:i for i,x in enumerate(states)}
 res={}
 def transition(x):
    if x in ix:
        A=zeros(1,len(states)*(n+2))
        A[0,ix[x]]=1
        return A
    if x in res:return res[x]
    raise ValueError()
 start=[tuple(a+(i==n-1) for i,a in enumerate(x)) for x in states]
 unstab=[x for x in start if x not in ix]
 rows=[]
 for x in unstab:
    j=next(i for i,a in enumerate(x) if a>=2)
    row=[]
    for k in range(3):
        y=list(x);y[j]-=2
        if j:y[j-1]+=2-k
        if j+1<n:y[j+1]+=k
        y=tuple(y)
        if y not in ix and y not in unstab:unstab.append(y)
        row.append((y,k*(j==n-1),Q(1+(k==1),4)))
    rows.append(row)
 A=eye(len(unstab));B=zeros(len(unstab),len(states)*(n+2))
 C=[zeros(len(unstab)) for k in range(3)]
 for i,row in enumerate(rows):
    for y,k,q in row:
        if y in ix:B[i,k*len(ix)+ix[y]]+=q
        else:C[k][i,unstab.index(y)]+=q
 R=[]
 for k in range(n+2):
    R.append((A-C[0]).inv()*(B[:,k*len(ix):(k+1)*len(ix)]+sum((C[t]*R[k-t] for t in range(1,min(2,k)+1)),zeros(len(unstab),len(ix)))))
 K=[zeros(len(ix)) for k in R]
 for i,s in enumerate(start):
    if s in ix:K[0][i,ix[s]]=1
    else:
        for M,L in zip(K,R):M[i,:]=L[unstab.index(s),:]
 M=sum(K,zeros(len(ix)))
 v=(M.T-eye(len(ix))).nullspace()[0].T
 p=v/sum(v)
 return p,K,M
if __name__=='__main__':
 for n in [2,3]:
    p,K,M=kernel(n)
    f=Matrix([x[0] for x in product(range(2),repeat=n)])
    d=(eye(M.rows)-M)*f
    print(n,p)
    if n==2:
        print(K,M,d)
    print('tail', (p*(M**2-K[0]**2-K[1]*K[0]-K[0]*K[1])*d)[0])
    E=sum((i*K[i] for i in range(len(K))),zeros(M.rows))
    print('mean',(p*(E*M+M*E)*d)[0])
