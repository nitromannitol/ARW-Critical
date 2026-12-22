import numpy as np, subprocess,io,itertools
def kernel(box):
    points=np.array(list(itertools.product(*[range(n) for n in box])))
    return ((np.abs(points[:,None]-points[None,:]).sum(axis=2)==1)/(2*len(box)))
def stat(P):
    S=str(len(P))+'\n'+' '.join(map(str,P.flatten()))+'\nthr 2\n'
    res=subprocess.run(['work/stat','1e-14','21'],input=S.encode(),stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True)
    H=np.loadtxt(io.BytesIO(res.stdout))
    return H[:,:-1],H[:,-1]
def cov(X,p):
    m=p@X
    return X.T@(p[:,None]*X)-np.outer(m,m)
if __name__=='__main__':
    for box in [(m,) for m in range(2,11)]+[(2,2),(2,3),(2,4),(3,3),(2,2,2)]:
        P=kernel(box)
        X,p=stat(P)
        M=cov(X,p)
        np.fill_diagonal(M,-1.)
        print(box,'max',M.max(),np.unravel_index(M.argmax(),M.shape),'min',M[M>-1].min())
        print('0',np.round(M[0,1:],7))
