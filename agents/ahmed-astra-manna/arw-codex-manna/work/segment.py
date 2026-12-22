from reproduce import *
def segment(P,U,r,Q):
    n=len(P);R=P.copy();R[np.ix_(U,U)]=Q
    outside=sorted(set(range(n))-set(U))
    R[np.ix_(outside,U)]=0 # only sample changes in the rows of the external sites
    ts=np.linspace(0.,1.,21)
    A=np.array([mean(pi((1-t)*R+t*P,r))[U]@G(Q) for t in ts])
    d=np.diff(A,axis=0)
    print('min slopes',d.min(0)*20,'end slopes',d[-1]*20)
if __name__=='__main__':
    for T,P,U,r,Q in examples():
        print(T,r);segment(P,U,r,Q)
    for T,P,U,_ in list(nested())[1:]:
        print(T);segment(P,U,'SSM',restrict(P,U))
    print('one site fixed',mean(pi(np.zeros((1,1)))))
