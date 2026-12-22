"""Rank-one interpolation at a fixed original marking, using all terminal-count tails."""
from returns import *
def scale(Q,P,r):
    h=G(Q)@(P-Q).sum(1)
    a=[]
    for t in np.linspace(0.,1.,11):
        p=pi(Q+t*(P-Q),r)
        tails=marks(p,h)[::-1].cumsum()[::-1][1:]
        a.append(tails)
    dd=np.diff(a,axis=0)
    print('min tail step %.8g, min mean step %.8g'%(dd.min(),dd.sum(1).min()))
    assert dd.min()>-1.e-11
if __name__=='__main__':
    for T,P,U,r,Q in allcases():
        if len(P)>len(Q):
            i=next(x for x in range(len(P)) if x not in U)
            R=P.copy();R[:,i]=0
            print(T,r,end=' ');scale(R,P,r)
        else:
            for i in np.where((P-Q).sum(1)>0)[0]:
                R=P.copy();R[i]=Q[i]
                print(T,r,i,end=' ');scale(R,P,r)
    print('one site',end=' ');scale(np.zeros((1,1)),np.array([[.5]]),'SSM')
