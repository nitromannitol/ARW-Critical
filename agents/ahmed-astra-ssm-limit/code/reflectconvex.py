from reflect import *
def specr(n,maxlag=1024):
 P=kernel([n]);P[0,0]+=.5
 X,p=stat(P);v=2**np.arange(n)[::-1];p=p[np.argsort(X@v)]
 A=matrices(P)[-1]; X=seq(n).sum(1)
 y=(X-X@p)*p
 out=[]
 for i in range(maxlag):
    out.append(X@y)
    y=A@y
 return np.array(out)
if __name__=='__main__':
 base=0
 for i in range(1,9):
    f=specr(i)
    c=f-base
    v=2*np.real(np.fft.rfft(c))-c[0]
    print(i,'meanvar',f[0],c[0],np.round(c[1:6],4),'eigs',v.min(),v.max(),np.argmin(v),flush=True)
    base=f
