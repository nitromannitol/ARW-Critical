from boxes import *
def tail(n,l):
    P=path(n);P[-1,-1]=.5*l/(1+l)
    return P
@lru_cache(maxsize=100)
def m(n,l,r='SSM'):
    if n==0:return 0
    return mean(pi(tail(n,l),r)).sum()
if __name__=='__main__':
    for n in range(1,9):
        d=[m(n,l)-m(n-1,l+1) for l in [0,1,2,3,6,18,1000]]
        print(n,np.round(d,8),'delays',np.round([m(n,l)-m(n,0) for l in [1,2,3,6,18,1000]],6),flush=True)
