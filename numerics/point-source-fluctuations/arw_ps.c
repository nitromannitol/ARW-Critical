/* Point-source activated random walk on Z^d (d = 2, 3, 4).
   n active particles start at the origin. Sitewise representation: a site with
   one active particle uses an instruction that is "sleep" with probability q and
   otherwise a jump to a uniform neighbour; a site with two or more particles sends
   one to a uniform neighbour (sleep instructions there have no effect). A particle
   arriving at a site wakes a sleeper there. q = 1 is internal DLA.
   Output, one line per run: d n q seed V r_vol r_in r_out bmean bstd nb holes topplings
   [d = 2: then 16 pairs (Re, Im) of Fourier coefficients of the boundary radius R(theta) in 512 bins]
   V = visited sites; r_vol = radius of the ball of volume V; r_in = distance to the
   nearest exterior site; r_out = largest distance of a visited site; bmean, bstd = mean
   and standard deviation of |x| over the outer boundary (visited sites next to the exterior). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>
static uint64_t s[4];
static inline uint64_t rotl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static inline uint64_t nxt(void){uint64_t r=rotl(s[1]*5,7)*9,t=s[1]<<17;s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=rotl(s[3],45);return r;}
static uint64_t sm(uint64_t *x){uint64_t z=(*x+=0x9e3779b97f4a7c15ULL);z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;return z^(z>>31);}
int main(int argc,char**argv){
  if(argc<5){fprintf(stderr,"usage: d n q seed [rho_guess]\n");return 1;}
  int d=atoi(argv[1]); long n=atol(argv[2]); double q=atof(argv[3]); uint64_t seed=strtoull(argv[4],0,10);
  double rho=argc>5?atof(argv[5]):0.3; uint64_t z=seed*1000003ULL+12345; for(int i=0;i<4;i++)s[i]=sm(&z);
  double om=d==2?M_PI:d==3?4*M_PI/3:M_PI*M_PI/2;
  long R=(long)(1.25*pow(n/(rho*om),1.0/d))+8; long L=2*R+1;
  long N=1; long stride[4]; for(int i=0;i<d;i++){stride[i]=N;N*=L;}
  uint32_t *h=calloc(N,4); uint8_t *f=calloc(N,1); /* bit0 asleep, bit1 visited, bit2 in stack, bit3 border, bit4 exterior */
  if(!h||!f){fprintf(stderr,"memory\n");return 1;}
  long off[8]; for(int i=0;i<d;i++){off[2*i]=stride[i];off[2*i+1]=-stride[i];}
  /* mark border */
  for(long x=0;x<N;x++){long t=x;for(int i=0;i<d;i++){long c=t%L;t/=L;if(c==0||c==L-1){f[x]|=8;break;}}}
  long o=0; for(int i=0;i<d;i++)o+=R*stride[i];
  long cap=1<<20,top=0; long *st=malloc(cap*sizeof(long));
  h[o]=n; f[o]|=2|4; st[top++]=o; uint64_t topp=0; uint64_t qt=(uint64_t)(q*18446744073709551616.0); if(q>=1)qt=UINT64_MAX;
  int nd=2*d;
  while(top){
    long x=st[--top]; f[x]&=~4;
    for(;;){
      uint32_t k=h[x]; if(k==0)break; if(k==1&&(f[x]&1))break;
      if(k==1){ if(nxt()<qt){f[x]|=1;break;} }
      uint64_t u=nxt(); long y=x+off[(int)(((u>>32)*nd)>>32)];
      topp++; h[x]--; h[y]++; f[y]=(f[y]&~1)|2;
      if(f[y]&8){fprintf(stderr,"hit border: increase lattice (rho_guess)\n");return 2;}
      if(!(f[y]&4)){f[y]|=4; if(top==cap){cap*=2;st=realloc(st,cap*sizeof(long));} st[top++]=y;}
    }
  }
  /* exterior flood fill from a corner */
  long V=0; for(long x=0;x<N;x++){ if(f[x]&2)V++; if(h[x]>1||(h[x]==1&&!(f[x]&1))){fprintf(stderr,"unstable site\n");return 3;} }
  top=0; f[0]|=16; st[top++]=0;
  while(top){long x=st[--top]; long t=x; long c[4]; for(int i=0;i<d;i++){c[i]=t%L;t/=L;}
    for(int i=0;i<d;i++)for(int sg=-1;sg<=1;sg+=2){ long ci=c[i]+sg; if(ci<0||ci>=L)continue; long y=x+sg*stride[i];
      if(!(f[y]&2)&&!(f[y]&16)){f[y]|=16; if(top==cap){cap*=2;st=realloc(st,cap*sizeof(long));} st[top++]=y;}}}
  double rin=1e18,rout=0,bs=0,bs2=0; long nb=0,holes=0; int M=512; double *Rt=calloc(M,sizeof(double));
  for(long x=0;x<N;x++){ long t=x; double r2=0; long c[4]; for(int i=0;i<d;i++){c[i]=t%L-R;t/=L;r2+=(double)c[i]*c[i];}
    double r=sqrt(r2);
    if(f[x]&16){ if(r<rin)rin=r; continue; }
    if(!(f[x]&2)){holes++;continue;}
    if(r>rout)rout=r;
    int ext=0; for(int j=0;j<nd;j++){long y=x+off[j]; if(f[y]&16){ext=1;break;}}
    if(ext){nb++;bs+=r;bs2+=r*r; if(d==2){double th=atan2((double)c[1],(double)c[0]); int b=(int)((th+M_PI)/(2*M_PI)*M)%M; if(r>Rt[b])Rt[b]=r;}}
  }
  double bm=bs/nb, bsd=sqrt(fmax(0,bs2/nb-bm*bm)), rv=pow(V/om,1.0/d);
  printf("%d %ld %.4f %llu %ld %.4f %.4f %.4f %.4f %.4f %ld %ld %llu",d,n,q,(unsigned long long)seed,V,rv,rin,rout,bm,bsd,nb,holes,(unsigned long long)topp);
  if(d==2){ double mean=0;int cnt=0; for(int b=0;b<M;b++)if(Rt[b]>0){mean+=Rt[b];cnt++;} mean/=cnt;
    for(int k=1;k<=16;k++){double re=0,im=0; for(int b=0;b<M;b++){if(Rt[b]<=0)continue; double th=-M_PI+(b+0.5)*2*M_PI/M; re+=(Rt[b]-mean)*cos(k*th); im+=(Rt[b]-mean)*sin(k*th);} printf(" %.5f %.5f",re/cnt,im/cnt);} }
  printf("\n"); return 0;
}
