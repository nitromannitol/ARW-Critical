#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
static void measure(int d,long L,long R,long N,long*stride,long*off,uint32_t*h,uint8_t*f,long n,double q,unsigned long long seed,unsigned long long topp,double om){
  long cap=1<<20,top=0; long *st=(long*)malloc(cap*sizeof(long)); int nd=2*d;
  for(long x=0;x<N;x++){ if(h[x]>1||(h[x]==1&&!(f[x]&1))){fprintf(stderr,"unstable site\n");exit(3);} }
  long V=0; for(long x=0;x<N;x++) if(f[x]&2)V++;
  /* exterior flood fill from a corner */
  top=0; f[0]|=16; st[top++]=0;
  while(top){long x=st[--top]; long t=x; long c[4]; for(int i=0;i<d;i++){c[i]=t%L;t/=L;}
    for(int i=0;i<d;i++)for(int sg=-1;sg<=1;sg+=2){ long ci=c[i]+sg; if(ci<0||ci>=L)continue; long y=x+sg*stride[i];
      if(!(f[y]&2)&&!(f[y]&16)){f[y]|=16; if(top==cap){cap*=2;st=(long*)realloc(st,cap*sizeof(long));} st[top++]=y;}}}
  double rin=1e18,rout=0,bs=0,bs2=0; long nb=0,holes=0; int M=512; double *Rt=(double*)calloc(M,sizeof(double));
  for(long x=0;x<N;x++){ long t=x; double r2=0; long c[4]; for(int i=0;i<d;i++){c[i]=t%L-R;t/=L;r2+=(double)c[i]*c[i];}
    double r=sqrt(r2);
    if(f[x]&16){ if(r<rin)rin=r; continue; }
    if(!(f[x]&2)){holes++;continue;}
    if(r>rout)rout=r;
    int ext=0; for(int j=0;j<nd;j++){long y=x+off[j]; if(f[y]&16){ext=1;break;}}
    if(ext){nb++;bs+=r;bs2+=r*r; if(d==2){double th=atan2((double)c[1],(double)c[0]); int b=(int)((th+M_PI)/(2*M_PI)*M)%M; if(r>Rt[b])Rt[b]=r;}}
  }
  double bm=bs/nb, bsd=sqrt(fmax(0,bs2/nb-bm*bm)), rv=pow(V/om,1.0/d);
  printf("%d %ld %.4f %llu %ld %.4f %.4f %.4f %.4f %.4f %ld %ld %llu",d,n,q,seed,V,rv,rin,rout,bm,bsd,nb,holes,topp);
  if(d==2){ double mean=0;int cnt=0; for(int b=0;b<M;b++)if(Rt[b]>0){mean+=Rt[b];cnt++;} mean/=cnt;
    for(int k=1;k<=16;k++){double re=0,im=0; for(int b=0;b<M;b++){if(Rt[b]<=0)continue; double th=-M_PI+(b+0.5)*2*M_PI/M; re+=(Rt[b]-mean)*cos(k*th); im+=(Rt[b]-mean)*sin(k*th);} printf(" %.5f %.5f",re/cnt,im/cnt);} }
  printf("\n"); fflush(stdout); free(st); free(Rt);
}
