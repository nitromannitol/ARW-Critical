from finite import *
def calc(g):
 L=np.eye(g.n)-g.P
 ex=np.arange(g.N)
 N=np.array([i.bit_count() for i in range(g.N)])
 v=g.pi*N
 first=np.array([g.apply(v,i)-v for i in range(g.n)])
 D=-first@N
 R=np.array([[(g.apply(row,j)-row)@N for j in range(g.n)] for row in first])
 return D,R,L@D,L@R,L@R@L.T
if __name__=='__main__':
 g=Graph([[0,.870717079,.120895059],[.000551081948,0,.00306502487],[.149339063,.850640539,0]],[1.46538248,1.15417449,.85588764])
 print(calc(g)[-1])
 print(calc(line(7))[-1])
