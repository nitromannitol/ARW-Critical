import numpy as np,itertools
def isgood(W,V):
    # arrays for return table rows slots indexed total q_i=2 k
    n=len(W);m=len(W[0])-1
    H=np.array(list(itertools.product(range(2),repeat=n)))
    q=np.full_like(H,m)
    while True:
        C=(W[np.arange(n),q]+V[np.arange(n),q]).sum(axis=1)
        new=np.minimum(q,(C+H)//2)
        if np.array_equal(q,new):break
        q=new
    return q.sum(axis=1)==0
def random(n,m,side,two=False):
    L=np.zeros((n,m+1,n),dtype=int)
    A=L.copy();B=L.copy()
    for i in range(n):
        for k in range(1,m+1):
            for _ in range(2):
                j=i+(-1 if np.random.rand()<.5 else 1) if side else np.random.randint(-1,n+1)
                if 0<=j<n:
                    L[i,k,j]+=1
                else:
                    T=A if j<0 else B
                    T[i,k,i if side else np.random.randint(n)]+=np.random.randint(2+two)
    return [np.cumsum(W,axis=1) for W in (L,A,B)]
def compare(M):
    L,A,B=M
    a,b,c,d=[isgood(L,V) for V in [L*0,A,B,A+B]]
    return (a.sum()*d.sum()-b.sum()*c.sum(),np.array([a,b,c,d],dtype=int))
if __name__=='__main__':
 np.random.seed(432)
 for side in [True,False]:
    for m in [1,2,4]:
        for n in range(2,7):
            for i in range(3000):
                M=random(n,m,side,i%2)
                d,w=compare(M)
                if d>0:
                    print(side,n,m,d,w.tolist(),[T.tolist() for T in M],flush=True)
                    break
            else:
                print('ok',side,n,m,flush=True);continue
            break
