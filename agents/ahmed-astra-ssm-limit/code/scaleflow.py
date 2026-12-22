from intflow import *
def proba(P):
 n=len(P);X,p=stat(P);t=2**np.arange(n)
 q=np.zeros(2**n);q[(X@t).astype(int)]=p
 return q
def calc(P,r):
 a=r-.00001
 b=r
 return (proba(a*P)-proba(b*P))/(b-a)
if __name__=='__main__':
 for box in [[n]for n in range(2,11)]+[[2,3],[2,4],[3,3],[2,5],[2,2,2]]:
    P=kernel(box)
    for r in (.4,.7,.94,1.):
        D=calc(P,r)
        print(box,r,D[D>0].sum(),flow(D),flush=True)
