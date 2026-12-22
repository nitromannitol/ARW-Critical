from linejoint import exitmatrix
from trace_screen import upper,seq
import numpy as np
from itertools import product
for n in range(1,7):
    pi,A=exitmatrix(n)
    B=A.sum(0)
    U=upper(n) if n<=5 else seq(n).T
    f=(np.eye(len(pi))-B)@U.T
    P=pi[None,:]
    for k in range(1,12):
        R=np.zeros((len(P)+n+1,len(pi)))
        for i,M in enumerate(A): R[i:i+len(P)]+=P@M
        P=R
        tail=P[::-1].cumsum(0)[::-1]@f
        v=(np.arange(len(P))@P)@f
        i,j=np.unravel_index(np.argmax(tail),tail.shape)
        print(n,k,'tails max %.7f at %d'%(tail[i,j],i),'u',np.where(U[j])[0].tolist() if tail[i,j]>1e-6 else '', 'mean max %.7f'%(v.max()),flush=True)
