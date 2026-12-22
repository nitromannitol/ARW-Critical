from spectralresp import *
from sym import sym
def mom(P):
    n=len(P); X,G,v,C,pi,grad,R,L=spec(P,list(range(n)))
    # F[i,j] = E binom(T_i,j,2)/k[j]^2
    F=np.einsum('sj,si,sl,lj->ij',R,1-v,-C[:,1:],G)
    if min(pi.real)<-1.e-7 or F.real.min()<-1.e-7:raise ValueError("small")
    return F
def main():
    np.random.seed(483)
    for ty in ['path','symmetric','reversible','directed']:
        for n in range(3,7):
            low=0.;args=None
            for i in range(370 if n<=4 else 130):
                if ty=='path':P=sym(n,2.,path=True)
                elif ty=='symmetric':P=sym(n,2.,path=False)
                else:P=ex(ty,n-1)
                P*=.94
                a=np.random.randint(n);b=np.random.randint(n)
                D=np.zeros((n,n));D[a,b]=1.
                try:F=mom(P+D*1.e-8j).imag/1.e-8
                except (ValueError,np.linalg.LinAlgError):continue
                if F.min()<low-1.e-8:
                    h=1.e-5
                    try:H=(mom(P+D*h)-mom(P-D*h))/(2*h)
                    except (ValueError,np.linalg.LinAlgError):continue
                    if np.max(abs(F-H))>max(1.e-8,abs(F.min())*.03):continue
                    low=F.min()
                    args=P,a,b,F
            print(ty,n,low,flush=True)
            if low<-1.e-7:
                print(args,flush=True)
if __name__=='__main__':main()
