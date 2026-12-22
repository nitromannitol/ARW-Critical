"""Raw path transfer with full parallel transmission in each direction, excluding spare arrows at vacant sites."""
import numpy as np, math
def coeff(n,k,l,p,ready):
    if n<k+l or ready and k+l<2:return 0.
    c=math.comb(n,k)*math.comb(n-k,l)*p**(k+l)*(1-2*p)**(n-k-l)
    if ready:c*=(k+l)*(k+l-1)/(n*(n-1))
    return c
def gen(d,L):
    p=.5/d
    A=np.zeros((L,L,L,L))
    for a,l,k,b in np.ndindex(A.shape):
        m=a+1+b
        A[a,l,k,b]=.5*(coeff(m//2*2,k+1,l,p,False)+coeff((m+1)//2*2,k+1,l,p,True))
    M=A.reshape(L*L,L*L)
    v=np.ones((L,L))
    for i in range(100):
        w=(M@v.ravel()).reshape(v.shape)
        r=w[0,0];v=w/r
    return r/p,v
if __name__=='__main__':
    for d in range(1,9):
        a,v=gen(d,15)
        print(d,a,v[:3,:3])
