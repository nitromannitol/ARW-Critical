from spectralresp import *
def mat(P,W):
    n=len(P)
    X,G,v,C,pi,grad,R,L=spec(P,W)
    f=C[:,1:]
    D=np.einsum('sa,sj,si->aji',f,1-v,R) # grad_{ij} pi(void at W_a)
    diff=np.einsum('lj,aji->ali',np.eye(n)-P,D)
    return D,diff,G
if __name__=='__main__':
 for n in [4,6,8]:
    P=kernel([n])*.999
    D,B,G=mat(P,[n-1])
    print('n',n)
    print('D')
    print(np.round(D[0],6))
    print('Laplacian')
    print(np.round(B[0],6))
    print('both')
    print(np.round(B[0]@(np.eye(n)-P),6))
