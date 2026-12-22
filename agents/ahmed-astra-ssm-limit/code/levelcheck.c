#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <math.h>
/* xoshiro256** */
static uint64_t s[4]={187634987983ul,239888067ul,6743824932946658ul,938235823ul};
static inline uint64_t rot(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static inline uint64_t rnd(void){
    uint64_t r=rot(s[1]*5,7)*9,t=s[1]<<17;
    s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=rot(s[3],45);
    return r;
}
static uint64_t bits;
static int count=0;
static inline unsigned pairbits(void){if (!count){bits=rnd();count=32;}count--;unsigned a=bits&3;bits>>=2;return a;}
#define MAX 20480
#include <assert.h>
#define N 12
#define K 16
#define M 4096
int g[N+1][M],a[N+1][M],e[N+1],slev[N+1],ilast[N+1],b[N+1][M],c[N+1][M];
int hits[K][1<<N];
int main(int argc,char** argv){
    int n=atoi(argv[1]),reps=atoi(argv[2]);assert(n<=N&&n>=1);
    for(int r=0;r<reps;r++){
      slev[n]=K-1;
      for(int j=n;j>0;j--){
        e[j]=pairbits()==0;
        int i=0;
        do {
           int q=pairbits();++i;assert(i<M);
           a[j][i]=a[j][i-1]+(q&1)+(q>>1);
        }while(a[j][i]<=slev[j]+j);
        ilast[j]=i;
        slev[j-1]=e[j]+2*i-a[j][i];assert(slev[j-1]<M);
      }
      for(int j=1;j<=n;j++){
        int q[M],m=0;
        for(int i=0;i<ilast[j];i++){
           q[i]=g[j-1][e[j]+2*i-a[j][i]]-2*i;
           if(q[i]>m)m=q[i];
        }
        int i=ilast[j]-1;
        for(int d=slev[j];d>=0;d--){
          while(q[i]<m-d){i--;assert(i>=0);}
          b[j][d]=e[j]+2*i-a[j][i]; c[j][d]=q[i]-m+d;
          assert(0<=c[j][d]&&c[j][d]<=1);
          g[j][d]=a[j][i];
        }
        for(int d=slev[j];d>=0;d--){
           g[j][d]-=g[j][0];assert(0<=g[j][d]&&g[j][d]<=d+j);
        }
      }
      for(int d=0;d<K;d++){
        int at=d,z=0;
        for(int j=n;j>=1;j--){
           z=2*z+1-c[j][at];
           at=b[j][at];
        }
        hits[d][z]++;
      }
    }
    for(int d=0;d<K;d++){
       for(int i=0;i<(1<<n);i++)printf("%d ",hits[d][i]);puts("");
    }
}
