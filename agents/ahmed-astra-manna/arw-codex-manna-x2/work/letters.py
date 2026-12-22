"""Two input types acting on a common bit. Open steps emit a type-specific
output and an extra one on 1->0. Every output returns as type i with probability r_i."""
from math import factorial as fact
def comb(n,k):return fact(n)//(fact(k)*fact(n-k))
import numpy as np
from collections import defaultdict
def flip(z,p,n):
    stages={(z,1):1.}
    prob=[0.,0.]
    for _ in range(n):
        nxt=defaultdict(float)
        for (s,k),mass in stages.items():
            for j in range(2+s):
                v=mass*comb(1+s,j)*p**j*(1-p)**(1+s-j)
                if k-1+j>0:nxt[1-s,k-1+j]+=v
                else:prob[1-s]+=v
        stages=nxt
    assert sum(stages.values())<1e-20
    return prob[1-z]
def law(r,a,n=96):
    p=sum(r)
    x,y=[flip(z,p,n) for z in (0,1)]
    pi=[y/(x+y),x/(x+y)]
    D=1-1.5*p
    v=np.zeros((n+1,n+1))
    for z in range(2):
        for t in range(n+1):
            m=t+(t+z)//2
            for i in range(t+1):
                k,l=i-a[0],t-i-a[1]
                if k<0 or l<0 or k+l>m: continue
                v[i,t-i]+=D*pi[z]*comb(m,k)*comb(m-k,l)*r[0]**k*r[1]**l*(1-p)**(m-k-l)
    return np.cumsum(np.cumsum(v[::-1,::-1],axis=1),axis=0)[::-1,::-1]
if __name__=='__main__':
    for a in [(0,0),(1,0),(-1,0)]:
        v=law([.03,.02],a);w=law([.09,.075],a)
        print(a,'masses',v[0,0],w[0,0],'min joint upper tail delta',np.min(w-v),'P(both>=1) delta',w[1,1]-v[1,1])
        assert np.min(w-v)>-1e-12 and (a[0]<0 or max(abs(1-v[0,0]),abs(1-w[0,0]))<1e-12)
