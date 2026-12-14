from pathlib import Path
from random import Random
from collections import deque
import sys, math, zlib
def buildPDF(output,w,h,content):
    content=zlib.compress(content.encode('ascii'),9)
    objs=[b'<< /Type /Catalog /Pages 2 0 R >>',
    b'<< /Type /Pages /Count 1 /Kids [3 0 R] >>',
    f'<< /Type /Page /Parent 2 0 R /MediaBox [0 0 {w} {h}] /Resources << >> /Contents 4 0 R >>'.encode(),
    f'<< /Filter /FlateDecode /Length {len(content)} >>\nstream\n'.encode()+content+b'\nendstream']
    data=b'%PDF-1.4\n%\xed\xec\xaf\xaf\n'
    offsets=[]
    for i,o in enumerate(objs):
        offsets.append(len(data))
        data+=f'{i+1} 0 obj\n'.encode()+o+b'\nendobj\n'
    n=len(data)
    data+=b'xref\n0 5\n0000000000 65535 f \n'
    for o in offsets:data+=f'{o:010d} 00000 n \n'.encode()
    data+=f'trailer << /Size 5 /Root 1 0 R >>\nstartxref\n{n}\n%%EOF\n'.encode()
    Path(output).write_bytes(data)

def step(rng,a):
    while True:
        u=1.-rng.random()
        k=int(u**(-1./a))
        if rng.random()*k*(-math.expm1(-a*math.log1p(1./k))) < 1.-2.**-a:
            return k if rng.getrandbits(1) else -k

def avalanche(rng,alpha,rho=.52,s=.5,n=4100):
    pending=deque([(0,0,0)])
    bits={0:0}
    edges=[]
    while pending:
        x,i,j=pending.popleft()
        bit=bits[x]
        bits[x]=int(rng.random()<s)
        for _ in range(1+bit-bits[x]):
            y=x+step(rng,alpha)
            if y not in bits:
                bits[y]=int(rng.random()<rho)
            edges.append((x,y,i,j))
            if len(edges)>n:return
            pending.append((y,i+1,len(edges)))
    return edges

def series(alpha,N,lower=900,upper=2000):
    rng=Random(511)
    i=0
    while i<N:
        e=avalanche(rng,alpha)
        if e and lower<=len(e)<=upper:
            yield i,e
            i+=1
def col(c):return ' '.join('%.4f'%(n/255.) for n in bytes.fromhex(c))
def paint(e,W,H,style,threshold):
    p=sorted({0}|{y for x,y,i,j in e})
    X={x:3+(W-6)*i/(len(p)-1) for i,x in enumerate(p)}
    Y=max(i for x,y,i,j in e)+1
    q=['1 J 1 j\n']
    edges=sorted(e,key=lambda edge:abs(edge[1]-edge[0]),reverse=True)
    for x,y,i,j in edges:
        v=abs(x-y)
        dx=abs(X[x]-X[y])
        if v>=threshold: c='cd4c2f'
        else:c='195d76'
        if style=='space':
            y1=H-4-(H-8)*i/Y
            y2=H-4-(H-8)*(i+1)/Y
            q.append('%s RG %.3f w %.2f %.2f m %.2f %.2f l S\n'%(col(c),.74 if v<threshold else .55,X[x],y1,X[y],y2))
        if style=='arc':
            h1=H/2
            rad=(H/2-2)*math.sqrt(dx/(W-6))
            h2=h1+rad*1.333*(1 if y>x else -1)
            q.append('%s RG %.3f w %.2f %.2f m %.2f %.2f %.2f %.2f %.2f %.2f c S\n'%(col(c),.85 if v<threshold else .87,X[x],h1,X[x],h2,X[y],h2,X[y],h1))
    return ''.join(q)
def show(alpha,N):
    W,H=460,254
    q=[]
    for i,e in series(alpha,N):
        print(i,len(e),len(set(y for x,y,u,v in e)|{0}),max(i for x,y,i,j in e),sum(abs(x-y)>=512 for x,y,i,j in e))
        for j,style in enumerate(['space','arc']):
            q.append('q 1 0 0 1 %d %d cm\n'%(W*(2*(i%2)+j),(N//2-i//2-1)*H))
            q.append(paint(e,W,H,style,512))
            q.append('Q\n')
    buildPDF("obj/options.pdf",4*W,N//2*H,''.join(q))
def final():
    i,e=list(series(.25,11,390,830))[-1]
    p={0}|{y for x,y,i,j in e}
    print(i,len(p),len(e),max(p),min(p),sum(abs(x-y)>=32768 for x,y,i,j in e))
    Path("obj/figure.txt").write_text(str(e))
    buildPDF("obj/step-figure.pdf",468,270,paint(e,468,270,"arc",32768))
if __name__=="__main__":final()

