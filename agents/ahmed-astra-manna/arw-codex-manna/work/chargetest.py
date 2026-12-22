from returns import *
def test(T,P,U,r,Q):
    n=len(P); A=np.eye(n)-P
    if n>6:return
    M=P*.96;eps=.00001
    D=np.zeros((n,n,n))
    baseline=mean(pi(M,r))
    for i in range(n):
        for j in range(n):
            B=M.copy();B[i,j]+=eps
            E=M.copy();E[i,j]+=eps/2
            D[i,j]=(4*mean(pi(E,r))-mean(pi(B,r))-3*baseline)/eps
    H=np.eye(n)-M
    C=H.T@D.transpose(2,0,1)@H.T
    print(T,r,'charge',np.round(C[0],6),'diagonals',np.round(np.einsum('iii->i',C),6),flush=True)
if __name__=='__main__':
    for x in itertools.chain(allcases(),symmetric_edge_cases()):test(*x)
    test('one',np.zeros((1,1)),[0],'SSM',np.zeros((1,1)))
    for i in range(3,7):test('path',path(i),[], 'SSM',None)
