from test import *
from trace import trace
from marks import exits
from itertools import product as cart
def hitlaw(p,pi,i,cred):
    g=G(p)
    h=g[:,i]/g[i,i]
    a=np.zeros(max(sum(s) for s in pi)+1)
    for z,pr in pi.items():
        poly=np.array([pr])
        for j,r in enumerate(z):
            for t in range(r):
                u=h[j]
                if j==i and not cred[t]:u-=1./g[i,i]
                poly=np.convolve(poly,[1.-u,u])
        a[:len(poly)]+=poly
    return a
def diff(a,b):
    u=np.zeros(max(len(a),len(b)));u[:len(a)]+=a;u[:len(b)]-=b
    return max(0,np.max(np.cumsum(u)))
def check(p,S,k,q):
    r=trace(p,S)
    l=law(p,k);m=law(q,k);d=law(r,k)
    W=sorted(set(range(len(p)))-set(S));B=(k or 2)-1
    gap=1.e10;err=0.
    for j,i in enumerate(S):
        bonus=np.array([1.])
        for w in W:
            v=G(p)[w,i]/G(p)[i,i]
            a=np.zeros(B+1)
            for z in range(B+1):a[:z+1]+=np.polynomial.polynomial.polypow([1-v,v],z)/(B+1.)
            bonus=np.convolve(bonus,a)
        for cred in cart((0,1),repeat=B):
            top=hitlaw(p,l,i,cred)
            small=hitlaw(q,m,j,cred)
            mid=hitlaw(r,d,j,cred)
            err=max(err,diff(top,np.convolve(mid,bonus)),diff(mid,small))
        increase=sum(max(0.,sum(t for h,t in l.items() if h[i]>=b)-sum(t for h,t in m.items() if h[j]>=b)) for b in range(1,B+1))
        sl=mn(l)@G(p)[:,i]-mn(m)@G(q)[:,j]-increase-.5*B*sum(G(p)[W,i])
        gap=min(gap,sl)
    return err,gap
if __name__=='__main__':
    for name,p,S,k,t in tests():print(name,check(p,S,k,pair(p,S,t)))
    print('singleton',check(np.zeros((1,1)),[0],2,np.zeros((1,1))))
