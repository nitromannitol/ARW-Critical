from pos import *
def check(V,U,scale=1):
 P=V*scale;n=len(P)
 X,p=stat(P);Y,q,A,B,R=op(P[np.ix_(U,U)])
 m=len(U)
 if np.max(abs(q-q.clip(0)))>1.e-9:return
 r=np.zeros(len(q))
 np.add.at(r,(X[:,U]@2**np.arange(m)[::-1]).astype(int),p)
 D=r-(A@r)
 G=np.linalg.inv(np.eye(m)-P[np.ix_(U,U)])
 E=D@Y@G
 return E,D@Y,r-q,Y
if __name__=='__main__':
 for n in range(3,11):
    P=kernel([n])
    for width in [n-1,n-2]:
        U=np.arange((n-width)//2,(n+width)//2)
        for a in [1.,.999]:
            try:E,H,D,Y=check(P,U,a);break
            except ValueError:pass
        print(n,width,a,'min',round(E.min(),8), 'diag',round(E.diagonal().min(),8),'marg',round(H.min(),8),'E0',E[0].round(6),flush=True)
 for bx in [[2,2],[2,3],[2,4],[3,3],[2,2,2]]:
    P=kernel(bx); n=len(P)
    for j in range(min(n,3)):
        U=np.delete(np.arange(n),j)
        for a in [1.,.999]:
            try:E,H,D,Y=check(P,U,a);break
            except ValueError:pass
        print(bx,j,a,'min',round(E.min(),8), 'diag',round(E.diagonal().min(),8),'marg',round(H.min(),8), 'E0',E[0].round(6),flush=True)
