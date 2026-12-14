"""Coefficients in the probability t of each allowed internal step."""
import sympy as sp
from functools import cache
from itertools import product
s = sp.symbols("s")
def count(graph, ss, cutoff):
    keep = sp.Rational(1, 2) if ss else s
    @cache
    def rec(bits, pending, n):
        if not n:
            return sum(bits)
        if not pending:
            return 0
        v, todo = pending[0], pending[1:]
        val = rec(bits, todo, n)
        for x in graph[v]:
            val -= rec(bits, todo, n-1)
            for b in [0,1]:
                prob = int(b != bits[x]) if ss else keep if b else 1-keep
                new = bits[:x]+(b,)+bits[x+1:]
                val += prob * rec(new, todo+(x,)*(1+bits[x]-b), n-1)
        return sp.expand(val)
    return [sp.factor(sum(keep**sum(bits)*(1-keep)**(len(graph)-sum(bits))*
                   rec(bits,tuple(i for i,a in enumerate(bits) if not a),j)
                   for bits in product([0,1],repeat=len(graph))))
            for j in range(cutoff+1)]

if __name__ == "__main__":
 for ss in [False,True]:
    print("SSM" if ss else "ARW")
    e=count([[1],[0]],ss,4)
    l=count([[1],[0,2],[1]],ss,4)
    b=count([[1,3],[0,2],[1,3],[0,2]],ss,4)
    print("edge",e,"path",l,"cycle",b)
    p4=sp.factor(l[4]-2*e[4])
    c4=sp.factor(b[4]-4*p4-4*e[4])
    print("edge 2,3 / path 4 / plaquette 4",e[2],e[3],p4,c4)
    print("second",sp.factor(e[3]/2+p4/2+c4/8))

