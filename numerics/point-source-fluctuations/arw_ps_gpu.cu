/* GPU version of arw_ps.c: same model, same output line, B independent samples per launch.
   Each round: a site with exactly one active particle uses one instruction (sleep with
   probability q, else a jump); a site with k >= 2 particles sends k-1 of them to uniform
   neighbours (sleep instructions are void there) and keeps one. All sleeps of a round are
   taken before all its jumps, which is a legal toppling order, so by the abelian property
   the final configuration has the same law as in the sequential CPU version.
   usage: arw_ps_gpu d n q seed0 B [rho_guess] [device] */
#include "measure.h"
#include <cuda_runtime.h>
__device__ __forceinline__ unsigned long long mix(unsigned long long z){z+=0x9e3779b97f4a7c15ULL;z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;return z^(z>>31);}
struct P{int d;long L,N,R;long stride[4];long off[8];unsigned long long qt;unsigned long long seed;int B;long lo,w;long boxN;};
__device__ __forceinline__ long site(const P&p,long t,int*b){ /* thread -> (sample, site in current box) */
  long s=t/p.boxN, r=t%p.boxN; *b=(int)s; long x=0; for(int i=0;i<p.d;i++){long c=r%p.w; r/=p.w; x+=(p.lo+c)*p.stride[i];} return s*p.N+x; }
__global__ void phaseA(P p,unsigned int*h,unsigned int*arr,unsigned char*f,long round,int*err){
  long t=blockIdx.x*(long)blockDim.x+threadIdx.x; if(t>=(long)p.B*p.boxN)return; int b; long x=site(p,t,&b);
  unsigned int k=h[x]; if(k==0)return; unsigned char fl=f[x]; if(k==1&&(fl&1))return;
  unsigned long long base=mix(p.seed+1000003ULL*b)^mix((unsigned long long)round*0x632be59bd9b4e019ULL+x);
  unsigned int m;
  if(k==1){ if(mix(base)<p.qt){f[x]=fl|1;return;} m=1; h[x]=0; } else { m=k-1; h[x]=1; }
  unsigned int cnt[8]={0,0,0,0,0,0,0,0}; int nd=2*p.d;
  for(unsigned int j=0;j<m;j++){ unsigned long long u=mix(base+0x9e3779b97f4a7c15ULL*(j+1)); cnt[(int)(((u>>32)*nd)>>32)]++; }
  for(int j=0;j<nd;j++) if(cnt[j]){ long y=x+p.off[j]; if(f[y]&8)*err=1; atomicAdd(&arr[y],cnt[j]); }
}
__global__ void phaseB(P p,unsigned int*h,unsigned int*arr,unsigned char*f,int*active,int*ext){
  long t=blockIdx.x*(long)blockDim.x+threadIdx.x; if(t>=(long)p.B*p.boxN)return; int b; long x=site(p,t,&b);
  unsigned int a=arr[x]; unsigned char fl=f[x];
  if(a){ h[x]+=a; arr[x]=0; if(!(fl&2)){ long r=x-(long)b*p.N; int mx=0; for(int i=0;i<p.d;i++){long c=r%p.L; r/=p.L; int dc=(int)labs(c-p.R); if(dc>mx)mx=dc;} atomicMax(ext,mx);} fl=(fl&~1)|2; f[x]=fl; }
  unsigned int k=h[x]; if(k>=2||(k==1&&!(fl&1))) *active=1;
}
int main(int argc,char**argv){
  if(argc<6){fprintf(stderr,"usage: d n q seed0 B [rho_guess] [device]\n");return 1;}
  P p; p.d=atoi(argv[1]); long n=atol(argv[2]); double q=atof(argv[3]); unsigned long long seed0=strtoull(argv[4],0,10); p.B=atoi(argv[5]);
  double rho=argc>6?atof(argv[6]):0.3; if(argc>7)cudaSetDevice(atoi(argv[7]));
  double om=p.d==2?M_PI:p.d==3?4*M_PI/3:M_PI*M_PI/2;
  p.R=(long)(1.25*pow(n/(rho*om),1.0/p.d))+8; p.L=2*p.R+1; p.N=1; for(int i=0;i<p.d;i++){p.stride[i]=p.N;p.N*=p.L;}
  for(int i=0;i<p.d;i++){p.off[2*i]=p.stride[i];p.off[2*i+1]=-p.stride[i];}
  p.qt=q>=1?~0ULL:(unsigned long long)(q*18446744073709551616.0);
  long tot=(long)p.B*p.N; unsigned int*h=(unsigned int*)calloc(tot,4); unsigned char*f=(unsigned char*)calloc(tot,1);
  for(long x=0;x<p.N;x++){long t=x;for(int i=0;i<p.d;i++){long c=t%p.L;t/=p.L;if(c==0||c==p.L-1){f[x]|=8;break;}}}
  long o=0; for(int i=0;i<p.d;i++)o+=p.R*p.stride[i];
  for(int b=0;b<p.B;b++){ if(b) memcpy(f+(long)b*p.N,f,p.N); h[(long)b*p.N+o]=n; f[(long)b*p.N+o]|=2; }
  unsigned int*dh,*da; unsigned char*df; int*dact,*derr,*dext;
  if(cudaMalloc(&dh,tot*4)||cudaMalloc(&da,tot*4)||cudaMalloc(&df,tot)||cudaMalloc(&dact,4)||cudaMalloc(&derr,4)||cudaMalloc(&dext,4)){fprintf(stderr,"cuda memory\n");return 1;}
  cudaMemcpy(dh,h,tot*4,cudaMemcpyHostToDevice); cudaMemcpy(df,f,tot,cudaMemcpyHostToDevice); cudaMemset(da,0,tot*4); cudaMemset(derr,0,4); cudaMemset(dext,0,4);
  long round=0; int act=1, ext=0;
  while(act){
    p.lo=p.R-ext-66; if(p.lo<1)p.lo=1; p.w=2*(p.R-p.lo)+1; p.boxN=1; for(int i=0;i<p.d;i++)p.boxN*=p.w;
    long th=(long)p.B*p.boxN; int bs=256; long nb=(th+bs-1)/bs;
    for(int r=0;r<64;r++){ p.seed=seed0; if(r==63)cudaMemset(dact,0,4);
      phaseA<<<nb,bs>>>(p,dh,da,df,round,derr); phaseB<<<nb,bs>>>(p,dh,da,df,dact,dext); round++; }
    cudaMemcpy(&act,dact,4,cudaMemcpyDeviceToHost); cudaMemcpy(&ext,dext,4,cudaMemcpyDeviceToHost);
    int e; cudaMemcpy(&e,derr,4,cudaMemcpyDeviceToHost); if(e){fprintf(stderr,"hit border: increase rho_guess margin\n");return 2;}
    if(ext+2>=p.R){fprintf(stderr,"cluster reached the border\n");return 2;}
  }
  cudaError_t ce=cudaGetLastError(); if(ce){fprintf(stderr,"cuda: %s\n",cudaGetErrorString(ce));return 4;}
  cudaMemcpy(h,dh,tot*4,cudaMemcpyDeviceToHost); cudaMemcpy(f,df,tot,cudaMemcpyDeviceToHost);
  fprintf(stderr,"rounds %ld\n",round);
  for(int b=0;b<p.B;b++) measure(p.d,p.L,p.R,p.N,p.stride,p.off,h+(long)b*p.N,f+(long)b*p.N,n,q,seed0*1000+b,(unsigned long long)round,om);
  return 0;
}
