from cov import *
def tests(P,holes=False,factor=1):
    X,p=stat(P);n=len(P)
    if holes:X=1-X
    D={tuple(x):q for x,q in zip(X,p)}
    worst=0;wi=None
    for x,j in zip(X,p):
        A=np.flatnonzero(1-x);k=len(A)
        if k<2:continue
        Y=np.eye(n)[A]
        a=np.array([D.get(tuple(x+y),0) for y in Y])/j
        H=np.array([[D.get(tuple(x+y+v),0) for v in Y] for y in Y])/j
        H=(H/(a[:,None]*a[None,:]))-(1-1/(k+n*(factor-1)))
        b=max(np.linalg.eigvalsh(H))
        if b>worst:worst=b;wi=A
    print(n,worst,wi,flush=True)
def matrix(P):
    X,p=stat(P)
    k=np.where(X.sum(axis=1)==len(P))[0][0]
    def val(Z):
        return np.array([p[np.where((X==z[None,:]).all(1))[0][0]]/p[k] if z.min()>=0 else 0. for z in Z])
    Y=np.eye(len(P))
    p1=val(1-Y)
    M=np.array([val(1-Y-y) for y in Y])
    M=M/np.outer(p1,p1)-1
    np.fill_diagonal(M,0)
    return M
if __name__=='__main__':
    for n in range(2,10):
        P=kernel([n])
        tests(P);print('condfull',np.round(matrix(P)[0],7))
    for box in [[2,2],[2,3],[3,3],[2,2,2]]:
        tests(kernel(box))
