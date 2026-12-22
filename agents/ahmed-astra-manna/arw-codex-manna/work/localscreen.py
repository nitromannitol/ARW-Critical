from revscan import paired
from fourier import *
from scan import batch
def scan(n,b,nt):
    for kind in [0,1]:
        best=0
        for s in range(nt):
            P=paired(n,b,s) if kind else batch(n,b,s)[1]
            try:
                g=np.linalg.inv(np.eye(n)-P)
                c,_,m,p=cov(P)
            except np.linalg.LinAlgError:continue
            d=c@(np.eye(n)-P)[:,None,:,:]
            r=g[:,None,:,:]*g.transpose(0,2,1)[:,:,None,:]
            t=np.where(r>1.e-7,abs(d)/r,0.)
            t[g.max((1,2))>20]=0
            for _ in range(3):
                z=np.unravel_index(t.argmax(),t.shape)
                if t[z]<=best:break
                i=z[0]
                if np.linalg.cond(spectral(P[i],extra=True)[2])<2.e4:
                    best=t[z];print(n,kind,s,best,z[1:],d[z],P[i].tolist(),flush=True);break
                t[i]=0
        print('DONE',kind,n,best,flush=True)
if __name__=='__main__':
    for n,b,nt in [(3,700,100),(4,250,100),(5,70,120)]:scan(n,b,nt)
