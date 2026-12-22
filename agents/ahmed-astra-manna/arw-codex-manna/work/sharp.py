"""Necessary intensity from the empty-list event; a saturation test at the rare edge."""
from returns import *
def zero(P,r):return pi(P,r)[(0,)*len(P)]
def rat(P,Q,r):
    return np.log(zero(P,r)/zero(Q,r))/(np.linalg.slogdet(np.eye(len(Q))-Q)[1]-np.linalg.slogdet(np.eye(len(P))-P)[1])
if __name__=='__main__':
    for T,P,U,r,Q in itertools.chain(allcases(),symmetric_edge_cases()):
        A=P.copy();A[U]=0;A[np.ix_(U,U)]=Q
        m=rat(P,A,r)
        print(T,r,'empty lower bound',m)
        assert m<1+1.e-9
    print('one site',rat(np.array([[.5]]),np.zeros((1,1)),'SSM'))
    sys.path.insert(0,'inputs/round2-fable')
    from engine_mixed import MixedNet
    for a in (1./8,1./32,1./128):
        s=a**5
        P=np.array([[0,a,0,0],[1-a,0,a,0],[0,1-a,0,a],[1,0,0,0.]])
        Q=P[:3,:3]
        x=(1,np.array([[1-s,s],[1-s,s]]),np.array([1-s,s]))
        z=MixedNet(P,[rule('SSM')]*3+[x]).pi()[0]
        m=np.log(z/zero(Q,'SSM'))/(np.linalg.slogdet(np.eye(3)-Q)[1]-np.linalg.slogdet(np.eye(4)-P)[1])
        print('vertex insertion',a,s,'empty lower bound',m)
        assert .4<m<1.
