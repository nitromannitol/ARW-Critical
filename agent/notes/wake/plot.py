import numpy as np, zlib
from scipy.ndimage import gaussian_filter, map_coordinates
from pathlib import Path
import sys
def outputPDF(output, rgb):
    H,W,_=rgb.shape
    content=b'q 468 0 0 %.3f 0 0 cm /Data Do Q\n'%(468*H/W)
    data=zlib.compress(rgb.tobytes(),9)
    objs=[b'<< /Type /Catalog /Pages 2 0 R >>',
          b'<< /Type /Pages /Count 1 /Kids [3 0 R] >>',
          b'<< /Type /Page /Parent 2 0 R /MediaBox [0 0 468 %.3f] /Resources << /XObject << /Data 5 0 R >> >> /Contents 4 0 R >>'%(468*H/W),
          b'<< /Length %d >>\nstream\n'%len(content)+content+b'endstream',
          b'<< /Type /XObject /Subtype /Image /ColorSpace /DeviceRGB /BitsPerComponent 8 /Width %d /Height %d /Filter /FlateDecode /Length %d >>\nstream\n'%(W,H,len(data))+data+b'\nendstream']
    pdf=b'%PDF-1.4\n%\xed\xec\xaf\xaf\n'
    offsets=[]
    for i,o in enumerate(objs):
        offsets.append(len(pdf))
        pdf+=f'{i+1} 0 obj\n'.encode()+o+b'\nendobj\n'
    n=len(pdf)
    pdf+=b'xref\n0 6\n0000000000 65535 f \n'
    for o in offsets: pdf+=f'{o:010d} 00000 n \n'.encode()
    pdf+=f'trailer << /Size 6 /Root 1 0 R >>\nstartxref\n{n}\n%%EOF\n'.encode()
    Path(output).write_bytes(pdf)
# Interpolate jump counts at high resolution and project the graph to an inclined plane.
# In this diagram height and fill encode the same scalar, with light from the left.
N=321
R=N//2
u=np.fromfile('obj/sample.i4',dtype='<i4').reshape(N,N).astype(float)
u/=u.max()
M=2600
k=1.02
height=float(sys.argv[1])
elev=float(sys.argv[2])
name=sys.argv[3]
sine=np.sin(elev*np.pi/180)
cos=np.cos(elev*np.pi/180)
tone=np.array([[19,26,67],[19,67,120],[29,121,154],[53,164,164],[127,197,154],[202,220,128],[248,199,91],[255,237,171.]])
az=np.linspace(-k,k,M)
Y=az[:,None]
X=az[None,:]
v=np.maximum(0,map_coordinates(u,[np.broadcast_to((1+Y)*R,(M,M)),np.broadcast_to((1+X)*R,(M,M))],order=3))
v[Y**2+X**2>1]=0
z=v*height
gy,gx=np.gradient(gaussian_filter(z,3.),2*k/(M-1))
light=np.array([-.6,.25,1.0])
light/=np.linalg.norm(light)
factor=(light[2]-gx*light[0]-gy*light[1])/np.sqrt(1+gx**2+gy**2)
factor=.66+.37*np.maximum(0,factor)
depth=(Y*sine+z*cos)
scale=(M-1)/(2*k)
hi=(np.max(depth)+.014)*scale
H=int(hi+scale*(sine+.014))+1
rgb=np.full((H,M,3),255,np.uint8)
for i,x in enumerate(az):
    if abs(x)>1: continue
    ok=np.where(az**2+x*x<=1)[0]
    # traverse front to back; keep each first crossing (occlusion)
    d0=depth[ok,i]*scale
    j=np.flatnonzero(d0>np.r_[-np.inf,np.maximum.accumulate(d0)[:-1]])
    d=d0[j]
    ind=ok[j]
    ids=np.arange(int(np.ceil(hi-d[-1])),int(np.floor(hi-d[0]))+1)
    shade=np.interp(hi-ids,d,factor[ind,i])
    values=np.interp(hi-ids,d,v[ind,i])
    for chan in range(3):
        rgb[ids,i,chan]=np.clip(np.interp(values,np.linspace(0,1,len(tone)),tone[:,chan])*shade,0,255)
print(H,M)
outputPDF('obj/'+name+'.pdf',rgb)

