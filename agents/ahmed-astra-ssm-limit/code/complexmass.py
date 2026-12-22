from fast_return import *
def value(P,t):
    n=len(P);X=seq(n);s=1-2*X
    Z=np.linalg.solve(np.eye(n)-t*P*s[:,:,None],s*(1-t*P.sum(1)))
    F=np.prod(np.where(X,Z[:,None,:],1.),axis=-1)
    pi=np.linalg.solve(F,np.eye(1,len(s))[0])
    m=pi@X
    cv=(X.T*pi)@X
    return np.r_[m[n//2],cv[n//2,n//2-1],pi[-1],np.max(abs(pi)),np.sum(abs(pi))]
def run():
 for typ in ('line','cycle','box','complete','transient'):
    print(typ,flush=True)
    for n in range(2,10):
        P=kernel([n])
        if typ=='cycle':P[-1,0]+=.5;P[0,-1]+=.5
        if typ=='complete':P=(1-np.eye(n))/(n-1)
        if typ=='transient':P=kernel([n])*.73
        if typ=='box':
            if n%2:continue
            P=kernel([2,n//2])
        x=np.arange(128)
        t=.978*np.exp(2j*np.pi*(x+.184)/len(x))
        vals=np.array([value(P,w) for w in t])
        coef=np.fft.fft(vals,axis=0)/len(x)/t[0]**x[:,None]
        print(n,'max',np.round(abs(vals).max(0),4),'mass',np.round(abs(coef[:60,:2]).sum(0),4),'tail',np.round(abs(coef[20:60,:2]).sum(0),4),flush=True)
        if n==6:print('6',np.round(coef[:24,0],5),flush=True)
if __name__=='__main__':run()
