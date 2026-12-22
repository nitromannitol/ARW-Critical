from fourier import *
def model(l,r,eps=.003,delta=1e-7,kind=0):
    n=l+r+2;P=np.zeros((n,n))
    for i,k,j in [(0,l,2),(1,r,l+2)]:
        ch=eps*np.ones(k)
        if kind==1:ch=eps**(np.arange(k)+1)
        for x,u in enumerate(ch):
            P[i,j+x]=u
            P[j+x,i]=1
        P[i,1-i]=1-ch.sum()-(i==0)*delta
    return P
if __name__=='__main__':
    for kind in (0,1):
        for n in range(7):
            for k in range(0,n+1):
                P=model(k,n-k,kind=kind)
                try:
                    m,p,F,_,_=spectral(P,extra=True)
                    print(kind,k,n-k,m[:2],m.sum(),np.linalg.cond(F))
                except np.linalg.LinAlgError:pass
