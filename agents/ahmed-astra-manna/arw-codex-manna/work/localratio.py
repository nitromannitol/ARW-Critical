from returns import *
def gap(T,P,U,r,Q):
    A=P.copy();A[U]=0;A[np.ix_(U,U)]=Q
    d=mean(pi(P,r))-mean(pi(A,r))
    g=G(P)-G(A)
    print(T,r,'site ratios',abs(d)/np.maximum(1.e-10,g.diagonal()))
if __name__=='__main__':
    for row in itertools.chain(allcases(),symmetric_edge_cases()):gap(*row)
    gap('one',np.array([[.5]]),[0],'SSM',np.zeros((1,1)))
