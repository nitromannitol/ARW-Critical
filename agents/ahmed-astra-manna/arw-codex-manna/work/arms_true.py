from reproduce import *
def model(l,r,eps=.05,delta=.0002,kind=0):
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
    for n in range(5):
        for k in range(n+1):
            P=model(k,n-k)
            try:
                p=pi(P)
                print(k,n-k,mean(p),mean(p).sum(),flush=True)
            except Exception as e:print(e)
