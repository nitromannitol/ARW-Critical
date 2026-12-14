import mpmath as m
m.mp.dps=70
n=4
a=m.mpf(".000442")
P=m.matrix([[0,0,m.mpf(".153"),a],[0,0,a/40,1-a-m.mpf('.000009')],[m.mpf(".153"),a/40,0,0],[a,1-a-m.mpf('.000009'),0,0]])
W=m.matrix(16,16)
qs=[]
for i in range(16):
 b=m.matrix([i>>j&1 for j in range(4)])
 q=m.lu_solve(m.eye(n)-P+2*m.diag(list(b))*P,2*b)
 qs.append(q)
 for l in range(16):
  W[l,i]=m.fprod([1-q[j] for j in range(4) if l>>j&1])
H=m.matrix([int(bool(i>>3 or i&3==3)) for i in range(16)])
w=m.lu_solve(W,H)
for p in [.9,2,2.5,3.,3.5,4]:
 print(p,float(sum(-q[0]*w[i]*m.exp(-p*sum(q)) for i,q in enumerate(qs))))
