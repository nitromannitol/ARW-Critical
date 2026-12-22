exec(open("work/decaycurv.py").read().split('L,K=')[0])
def test(K,L):
 rows=[np.zeros(len(list(itertools.combinations_with_replacement(range(K+1),L))))]
 for n in range(1,7):
    t,a=vals(n,L,K)
    rows.append(a*(n+1))
    if n>1:
        d=rows[-1]-2*rows[-2]+rows[-3]
        ix=dict(zip(t,range(len(t))))
        bad=[]
        for r in itertools.product([0,1,2],repeat=L):
            if sum(r)!=L:continue
            l=tuple(2*(j+1)for j,b in enumerate(r)for _ in range(b))
            i=ix[l]
            def data(a=(),c=0,j=0):
                if j==L:
                    yield a
                else:
                    for x in (range(c,2*j+2)if r[j]<2 else [c]):
                        yield from data(a+(2*j+2-x,)*r[j],x,j+1)
            for q in data():
                q=tuple(np.minimum.accumulate(q[::-1])[::-1])
                j=ix[q]
                if d[i]>d[j]+1e-10:bad.append((d[j]-d[i],l,q))
        print(L,n,len(bad),min(bad) if bad else '-',flush=True)
for L in (3,4,5,6):test(2*L,L)
