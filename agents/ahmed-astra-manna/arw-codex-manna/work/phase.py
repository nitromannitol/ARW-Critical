"""Check the reset probability and word marginals for the alternating-period example."""
from fractions import Fraction as F
def patterns(n):
    return ('01','0011')[n%2]
def occupied(w,z,i):
    return w[(i+z)%len(w)]=='1'
def test(r,n):
    N=2*r+1
    R=24*N*N*(2**N)
    best=F(1)
    for z in range(len(patterns(n))):
        targets=[i for i in range(-r,r+1) if occupied(patterns(n),z,i)]
        for j in range(len(patterns(n+1))):
            donors=[i for i in range(r+1,r+4*N+1) if occupied(patterns(n+1),j,i)]
            h=F(1)
            for x,y in zip(targets,donors):
                h*=F(R+1-y,R+1-x)
            assert len(donors)>=len(targets) and h>=1-F(1,2**N)
            best=min(best,h)
    print(n,r,'max failure / allowed',float((1-best)*2**N))
if __name__=='__main__':
    for r in [1,2,3,7,15,31,63,127]:
        for n in [1,2]:test(r,n)
    for n in (1,2):
        w=patterns(n)
        print(w,'P1',w.count('1')/len(w),'P00',sum((w*2)[i:i+2]=='00' for i in range(len(w)))/len(w))
