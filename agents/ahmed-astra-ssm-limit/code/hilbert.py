from pathproj import *
import scipy.linalg as la
def forms(P):
    S,p=Q(P)
    n=len(P); m=len(p)
    a,b=np.triu_indices(m)
    R=np.zeros((len(a),m,m))
    R[np.arange(len(a)),a,b]=1
    R[np.arange(len(a)),b,a]=1
    L=np.concatenate([(R@C-(R@C).transpose(0,2,1)).reshape(len(a),-1) for C in S],axis=1)
    T,u,z=la.svd(L,full_matrices=False)
    U=np.einsum('ak,aij->kij',T[:,u<1.e-9],R)
    print('n',n,'null',len(U),'near',u[-10:])
    print('tot rank',np.linalg.matrix_rank(np.vstack(U),tol=1.e-8))
    return U
if __name__=='__main__':
    from sym import sym
    np.random.seed(23)
    for n in [2,3,4,5]:
        for P in (.9*kernel([n]),sym(n,1,path=False)):
            forms(P)
