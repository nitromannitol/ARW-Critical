from boxes import *
def check(T,P,U,r,Q):
    c={'SSM':.5,'thr3':1.,'ARW':.25}[r]
    mu={'SSM':.5,'thr3':1.,'ARW':.5}[r]
    def calc(P):
        assert np.diag(P).max()==0
        def f(t):return mean(pi(t*P,r))
        h=.004
        z=f(h)-mu
        b=f(h/2)-mu
        D=(8*b-z)/h**2
        return max(abs(D-c*np.diag(P@P)))
    print(T,r,'quadratic abs error %.6g'%max(calc(P),calc(Q)),flush=True)
if __name__=='__main__':
    for ex in itertools.chain(allcases(),symmetric_edge_cases()):check(*ex)
    check('one',np.zeros((1,1)),[0],'SSM',np.zeros((1,1)))
    for s in [(5,),(2,3),(2,2,2)]:
        P=box(s)*len(s)
        L=np.prod(s[1:],dtype=int)
        A=P.copy();A[:L,L:]=0;A[L:,:L]=0
        for d in [len(s),5,10,20,40,80]:
            m=mean(pi(P/d)).sum()-mean(pi(A/d)).sum()
            print('shape',s,'ambient d',d,'scaled gain %.9g'%(m*(2*d)**2/L),flush=True)
