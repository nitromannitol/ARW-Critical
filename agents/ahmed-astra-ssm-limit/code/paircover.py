from coverpin import *
def test(n,full=True):
 D=law(n)
 w=(-2.,None)
 for m in range(n,1,-1) if full else [n]:
    for arr in itertools.combinations(range(n),m):
        if 0 not in arr:continue
        rest=list(set(range(n))-set(arr))
        mat=D.reshape([2]*n).transpose(rest+list(arr)).reshape(-1,2**m)
        for j,r in enumerate(mat):
            p=r*r[::-1]
            t,s=cover(p)
            if t>w[0]:w=(t,(arr,j,s))
            if t>1.e-9:return w
 return w
if __name__=='__main__':
 for i in range(3,12):print(i,test(i,i<=8),flush=True)
