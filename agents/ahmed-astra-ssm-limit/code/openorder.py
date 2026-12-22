import numpy as np
from scipy.optimize import linprog
def attempt(U,a,r):
 # per single launch time t integer, X(t), Z(t) = increments over (t-1,t]
 # i axis advances a launches, adds r returns and s exits
 n=len(U)
 X=np.r_[0,np.cumsum(U)]
 def delta(X,t):
    return X[t%n]+(t//n)*X[n]
 A=[]; I=[]
 def S(t):
    return t-delta(X,t)
 for t in range(n):
    good=all(S(t-l)<S(t)for l in range(2,2*n+1,2))
    b=t-a
    l=b
    while S(l-2)>=S(t)-a-r-4*n:
        l-=2
    while S(l)<S(t)-a-r:l+=2
    if l>b:raise AssertionError()
    x=sum([np.eye(n)[k%n]for k in range(l,t)],np.zeros(n))
    I.append(good);A.append(x)
 if sum(I)==0:return 999,None
 A=np.array(A)
 v=np.array(I)@A-sum(I)*a/float(n)
 # s cancels, take s=0
 m=np.min(v)
 return m,(n,a,r,v,I)
if __name__=='__main__':
 np.random.seed(335)
 for n in range(3,12):
    for j in range(10000):
        X=np.random.randint(0,n)
        U=np.random.multinomial(X,np.ones(n)/n)
        a=np.random.randint(n)
        q=min(sum(U[(t-l)%n]for l in range(1,a+1))for t in range(n))
        r=-q
        if X>=n or a*X+n*r+a>n:continue
        m,o=attempt(U,a,r)
        if m<-1.e-5:
            print(U,o);exit()
