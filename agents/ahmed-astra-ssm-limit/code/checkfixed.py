import ast
from share import *
s=open('work/fixedcov.txt').readlines()[1].strip()
d=ast.literal_eval(s[s.index('[[['):s.index(']]]')+3])
m=len(d[0])
M=np.array(d)
for j in range(1,7):
 for central in [1,3]:
    P=np.zeros((5,100,5),dtype=int)
    P[:,:j]=M[:,:j];P[1,j:,0]=2;P[2,j:,central]=2;P[3,j:,4]=2
    L=np.cumsum(P,axis=1)
    H=np.array(list(itertools.product(range(2),repeat=5)))
    q=np.full_like(H,99)
    while True:
        C=L[np.arange(5),q].sum(axis=1)
        new=np.minimum(q,(C+H)//2)
        if np.array_equal(q,new):break
        q=new
    print(j,central,list(np.flatnonzero(q.sum(1)==0)),np.max(q))
    if j==3 and central==1:
        print([(a,b.tolist())for a,b in enumerate(q)if a in [2,5,9,17,24]])
