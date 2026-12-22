import subprocess,io
from reflect import *
for n in (2,3,4,6):
    M=900000
    H=np.loadtxt(io.BytesIO(subprocess.check_output(['work/levelcheck',str(n),str(M)])))
    P=kernel([n])
    A=matrices(P)[0]
    X,p=stat(P);p=p[np.argsort(X@(2**np.arange(n)[::-1]))]
    F=seq(n)@np.arange(1,n+1)
    E=1+F-F@A
    Q=[]
    for it in range(len(H)):
        Q.append(E*p);E=E@A
    Q=np.array(Q)
    print(n,abs(Q.sum(1)-1).max(),(abs(H/M-Q)/np.sqrt(np.maximum(Q*(1-Q)/M,1/M**2))).max(),abs(H/M-Q).sum(1).max())
