from pathlib import Path
import re
def strip(s):
    s=re.sub(r'[\s(){}]','',s)
    return s
def norm(s):
    start=0
    while True:
        m=re.search(r'\\(?:t?frac|nf) *',s[start:])
        if not m:break
        a,b=start+m.start(),start+m.end()
        def arg(b):
            if s[b]=='{':
                c=b+1;t=1
                while t>0:
                    t+=(s[c]=='{')-(s[c]=='}')
                    c+=1
                return s[b:c],c
            if s[b]=='\\':
                m2=re.match(r'\\(?:[A-Za-z]+|.)',s[b:])
                return m2[0],b+len(m2[0])
            return s[b],b+1
        x,k=arg(b)
        y,c=arg(k)
        s=s[:a]+x+'/'+y+s[c:]
        start=a
    return strip(s)
for orig in sorted(Path('obj/body2').glob('[0-9]*tex')):
    a=orig.read_text().splitlines()
    b=Path(orig.name).read_text().splitlines()
    for n,(u,v) in enumerate(zip(a,b),1):
        if u==v or norm(u)==norm(v):continue
        x,y=norm(u),norm(v)
        k=next(i for i,(q,r) in enumerate(zip(x,y)) if q!=r)
        print(str(orig)[10:12],n,x[max(0,k-12):k+32],y[max(0,k-12):k+32])
