"""Connected supports of Taylor degree at most four, SSM, unit weights on edges."""
from series import *
def get(n,links):
    P=[[int((x,y) in links or (y,x) in links) for y in range(n)] for x in range(n)]
    A=[[0]*n for x in range(n)]
    return expand(A,P,4)
if __name__=='__main__':
    b=get(2,[(0,1)])
    t=get(3,[(0,1),(1,2)])
    s=get(4,[(0,1),(1,2),(2,3),(3,0)])
    print('single edge, 3-path ends and middle, square')
    for k in range(5):print(k,b[k][0],t[k][0],t[k][1],s[k][0])
    e=b[4][0]; end=t[4][0]-e; mid=t[4][1]-2*e
    four=s[4][0]-2*e-mid-2*end
    print('connected',e,end,mid,four)
    print('inverse degree expansion 2nd term',b[3][0]+end+mid/2+four/2)
