from forced import *
P=np.array([[0.,0.,1],[0,0,1.],[0,0,0]])
p={(1,0,0):.5,(0,1,0):.5};q={(1,1,1):.5,(0,0,1):.5}
for a in itertools.product(range(3),repeat=3):
    assert fill(P,p,a,[0,1])<=fill(P,q,a,[0,1])
print('all |demands| <=2 verified')
print('compulsory comparison',fill(P,p,[0,0,1],[0,0]),fill(P,q,[0,0,1],[0,0]))
