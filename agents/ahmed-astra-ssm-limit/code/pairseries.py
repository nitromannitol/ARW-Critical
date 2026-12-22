from pairgrad import *
def mom(P):
    n=len(P);X,G,v,C,pi,grad,R,L=spec(P,list(range(n)))
    return np.einsum("sj,si,sl,lj->ij",R,1-v,-C[:,1:],G)
def series(P,M=72,r=.5):
    Z=np.exp(2j*np.pi*(np.arange(M)+.31)/M)*r
    T=np.stack([mom(z*P) for z in Z])
    return np.fft.fft(T,axis=0)/(M*Z[0]**np.arange(M)[:,None,None])
if __name__=='__main__':
    for box in [[n] for n in range(2,9)]+[[2,3]]:
        P=kernel(box)
        try:
            T=series(P,r=.75)
            V=T[:45]
            a,b,c=np.unravel_index(V.real.argmin(),V.shape)
            print(box,'min',a,b,c,V[a,b,c], 'err',np.max(abs(V.imag)))
            if len(P)<5:
                print(np.round(T[:12,0,-1].real,6))
        except Exception as e:print(str(e))
