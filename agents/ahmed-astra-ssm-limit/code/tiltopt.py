exec(open('work/tiltpair.py').read().split('np.random.seed(8564)')[0])
import scipy.optimize as so,ast
def obj(x,p):
   q=p*np.exp(seq(3)[:,[0,2]]@x)
   m=seq(3)[:,1]>0; s=seq(3).sum(1)
   return (q[m]@s[m])/q[m].sum()-(q[~m]@s[~m])/q[~m].sum()
for row in open("work/tiltpair.txt"):
 if '[' not in row:continue
 P=np.array(ast.literal_eval(row[row.find(' [['):].strip()));n=len(P)
 p=sorted_stat(P)
 r=checks(p,n)
 if r[0]!=3:continue
 t=seq(3)
 J=np.array(r[2]);j=r[-1];s=t.copy();s[:,[1,j]]=s[:,[j,1]]
 p=p[J[s@(2**np.arange(2,-1,-1))]]
 z=so.minimize(obj,np.log(p[0]/p[[4,1]]),args=(p,),method='Nelder-Mead')
 print(row.split(' [')[0],z.fun,z.x,flush=True)
