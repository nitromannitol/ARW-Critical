from refcov import *
def calc(n,K,thick,sk=1):
 P=kernel([n]);P[0,0]+=.5
 X=seq(n);Y=X.sum(1)
 p=rev(ref(n))
 A=matrices(P)[-1]
 # upper bounds on past output at k=1...K
 keys=np.array(list(itertools.combinations_with_replacement(range(K+n+1),K)))
 D=np.zeros((len(keys),len(p)))
 for i in range(n+1):
    k=np.ones((1,len(p)))*p[None,:]
    for j in range(K,0,-1):
        k=(k*(Y[None,:]+j<=keys[:,j-1,None]+i))@A.T
    D[:,Y==i]=k[:,Y==i]
 r=2**thick
 D=(D-D.sum(1)[:,None]*p).reshape(len(keys),-1,r).sum(2)
 Z=D@X[::r,:n-thick]
 a,b=np.unravel_index(Z.argmin(),Z.shape)
 print(n,K,thick,'mean',Z[a,b],keys[a],b,flush=True)
 if Z[a,b]<-1.e-9 or sk<0:return
 for j,d in enumerate(D[::sk]):
    if d.max()<1.e-10 or d.min()>-1.e-10:continue
    t,I=flow(-d)
    if t>1.e-8:
        print('fail',t,keys[j*sk],I,flush=True);return
 print('flow OK',flush=True)
if __name__=='__main__':
 for n in range(2,9):
    calc(n,6 if n<=5 else 4,1,1 if n<=4 else 17)
