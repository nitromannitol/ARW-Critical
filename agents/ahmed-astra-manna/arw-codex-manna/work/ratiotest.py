from returns import *
def test(T,P,U,r,Q):
    a,b=pi(Q,r),lib.marg(pi(P,r),U)
    n=len(U)
    x=G(P)[np.ix_(U,U)];y=G(Q)
    M=[]
    for s in range(1,1<<n):
        W=[i for i in range(n) if (s>>i)&1]
        d=lib.marg(a,W);e=lib.marg(b,W)
        ratio=np.linalg.det(x[np.ix_(W,W)])/np.linalg.det(y[np.ix_(W,W)])
        tv=.5*sum(abs(d.get(h,0)-e.get(h,0)) for h in set(e)|set(d))
        M.append(((max(e[h]/max(d.get(h,0),1.e-14) for h in e if e[h]>1.e-14)-1)/max(ratio-1,1.e-13),tv/max(1-1/ratio,1.e-13),W))
    print(T,r,'rel and tv / charge',max(M,key=lambda v:v[0]),max(M,key=lambda v:v[1]),flush=True)
if __name__=='__main__':
    for x in itertools.chain(allcases(),symmetric_edge_cases()):test(*x)
    test('one',np.array([[.5]]),[0],'SSM',np.zeros((1,1)))
    for n in range(3,10):
        test('interval'+str(n),path(n),list(range(n-1)),'SSM',path(n-1))
