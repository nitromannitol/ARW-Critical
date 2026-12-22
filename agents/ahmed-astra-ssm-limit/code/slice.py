from cov import *
def probe(X,p):
    n=X.shape[1]
    h=X.sum(1)
    best=-1
    for k in range(1,n):
        q=p*(h==k)
        z=cov(X,q/q.sum())
        np.fill_diagonal(z,-1)
        if z.max()>best:best=z.max();r=(k,np.unravel_index(z.argmax(),z.shape))
    return best,r
if __name__=='__main__':
 for box in [(m,) for m in range(2,12)]+[(2,2),(2,3),(2,4),(3,3),(2,2,2)]:
    P=kernel(box)
    X,p=stat(P)
    print('box',box,*probe(X,p),flush=True)
