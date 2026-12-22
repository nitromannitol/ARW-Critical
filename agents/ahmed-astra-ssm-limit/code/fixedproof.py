import ast,itertools
B=ast.literal_eval('['+open('work/fixedgood.txt').read().split(' [[')[1].join(['[','']))
def calc(L,h):
    q=[200]*5
    while True:
        e=[sum(row[:x]) for row,x in zip(L,q)]
        m=[min(q[i],(h[i]+(e[i-1] if i else 0)+(2*q[i+1]-e[i+1] if i<4 else 0))//2)for i in range(5)]
        if m==q:return q
        q=m
def test(B,dump=False):
    L=[a+[r]*(200-len(a)) for a,r in zip(B,[0,0,0,2,2])]
    a=[]
    for h in itertools.product([0,1],repeat=5):
        q=calc(L,h)
        H=tuple(i+1 for i,v in enumerate(h) if v)
        if dump and len(H)<=2: print(H,q)
        if not any(q):a.append(H)
    return a
goal=test(B)
print(goal)
for j in range(20):
 b=[r[:j]for r in B]
 if test(b)==goal:break
for i in range(5):
 for j in range(len(b[i])):
    c=[r[:]for r in b]; c[i]=c[i][:j]
    if test(c)==goal:b=c;break
print(b)
print(test(b,True))
