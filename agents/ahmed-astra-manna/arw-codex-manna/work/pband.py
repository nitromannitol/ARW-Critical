from lineweight import *
def test(lo,hi,L):
    A=np.zeros((L,L,L,L))
    for a,l,k,b in np.ndindex(A.shape):
        m=a+b+1
        if m>=L:continue
        def term(n,ready):
            if n<k+1+l:return 0
            p=max(lo,min(hi,(k+l)/max(1.,2.*(n-1))))
            if not p:return .5*n*(1-ready)
            return .5*coeff(n,k+1,l,p,ready)/p
        A[a,l,k,b]=(term(m//2*2,False)+term((m+1)//2*2,True))*2.**(k+l-a-b)
    v=np.ones((L,L))
    for j in range(200):
        v=1.+np.einsum('ijkl,kl->ij',A,v)/.98
        if v.max()>1e6:break
    print(lo,hi,v.max(),v[0,:5],flush=True)
if __name__=='__main__':
    for lo,hi in [(.25,.25),(1/6,1/6),(0,1/6),(0,.125),(0,.10),(0,.05)]:test(lo,hi,30)
