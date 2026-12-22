from pos import op
from cov import *
def cal(P):
    X,p,A,B,R=op(P)
    m=len(X)
    C=(-1.)**((1-X)@(1-X).T)
    l=len(P)
    F=C@A.transpose(0,2,1)@C/m
    # row index initial Fourier input, col tested
    D=np.eye(m)[None,:,:]+F
    cols=np.abs(D).sum(axis=1)/2
    F0=(np.abs(D[:,-1,:]))/2
    for k in range(l):
        sel=(X.sum(1)==l-(k+1))
        S=np.where(X.T==0,cols,10000.)
        np.set_printoptions(precision=4)
        print(l,k+1,'min/max',round(S[:,sel].min(0).min(),5),round(S[:,sel].min(0).max(),5),'nonconstant',round((S-F0)[:,sel].min(0).max(),5),flush=True)
        if not k:print('single',S[:,sel].min(0),flush=True)
if __name__=='__main__':
 for n in range(2,10):
    try:cal(.999*kernel([n]))
    except (ValueError,np.linalg.LinAlgError):pass
 for box in [[2,2],[2,3],[2,2,2],[3,3]]:
    try:cal(.999*kernel(box))
    except (ValueError,np.linalg.LinAlgError):pass
