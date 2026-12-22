#include <stdio.h>
#include <stdint.h>
#include <assert.h>
#include <stdlib.h>
#include <string.h>
static uint64_t state[4]={11988121,7899835,77729921,584889};
static inline uint64_t rot(uint64_t x,unsigned k){return (x<<k)|(x>>(64-k));}
static inline uint64_t rnd(void){
    uint64_t *s=state,r=rot(s[1]*5,7)*9,t=s[1]<<17;
    s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=rot(s[3],45);return r;
}
#define N 750000
#define MAXPAIRS 10000000
static int d,n,tot,m,origin,r,sz[N],ht[N],old[N],q[N],off[N],a[N],work[N*3],head,goal[N],narr;
static int first[MAXPAIRS],second[MAXPAIRS],next[MAXPAIRS],steps[12],prefix[N],label[MAXPAIRS],extra[N],c[N];
static inline int jump(int i){int j=i+steps[(uint32_t)(rnd()>>32)*(uint64_t)(d*2)>>32];return sz[j]>=0?j:0;}
static inline void touch(int i){if(i&&!(ht[i]^=1))work[head++]=i;}
static void fire(void){
 while(head){
   int i=work[--head];
   assert(narr<MAXPAIRS);
   int y=jump(i),z=jump(i);
   next[narr]=off[i]; if(!off[i])first[prefix[i]=narr]=y;
   off[i]=narr;first[narr]=y;second[narr]=z;narr++;
   q[i]++;
   touch(y);touch(z);
 }
}
static int forward(int include_return){
 for(int i=1;i<tot;i++)if(sz[i]>=0&&sz[i]<=r){
    a[i]=old[i]; if(include_return)a[i]+=extra[i];c[i]=q[i];int b=0;
    for(int p=off[i];p>0;p=next[p]) {label[p]=b;b=p;}
    prefix[i]=b;
 }
 a[origin]+=1-include_return;
 int b=0;
 for(int i=1;i<tot;i++)if(sz[i]>=0&&sz[i]<=r&&a[i]>=2)work[head++]=i;
 while(head){
    int i=work[--head];
    while(a[i]>=2){
        a[i]-=2;int z=prefix[i];assert(z);
        prefix[i]=label[z];c[i]--;
        int v[2]={first[z],second[z]};
        for(int l=0;l<2;l++)if(v[l]&&sz[v[l]]<=r){
           if(++a[v[l]]==2)work[head++]=v[l];
        }else b++;
    }
 }
 return b;
}
int main(int argc,char**argv){
 d=atoi(argv[1]); n=atoi(argv[2]); int R=(n-1)/2;
 assert(d<=6&&n%2);
 long reps=atol(argv[3]); tot=1;origin=0;
 for(int j=0;j<d;j++){steps[2*j]=tot;steps[2*j+1]=-tot;origin+=tot*(R+1);tot*=n+2;}
 assert(tot<N);
 for(int i=0;i<tot;i++){
    int ii=i;
    for(int j=0;j<d;j++){int x=abs(ii%(n+2)-R-1);ii/=n+2;if(x>sz[i])sz[i]=x;}
    if(sz[i]>R)sz[i]=-1;
    if(sz[i]>=0)ht[i]=rnd()&1;
 }
 narr=1;
 for(int i=0;i<tot;i++)if(sz[i]>=0&&!ht[i])goal[m++]=i;
 for(int j=0;j<m;j++)touch(jump(goal[j]));
 fire();
 for(r=0;r<=R;r+=1+r/3){
   long f=0,b=0,u=0,p=0,pr=0,z=0,uu=0,miss=0,zero=0;
   for(long k=0;k<reps;k++){
       memcpy(old,ht,tot*sizeof(int));memset(q,0,tot*sizeof(int));memset(off,0,tot*sizeof(int));narr=1;
       touch(origin);fire();if(narr==1)continue;
       memset(extra,0,tot*sizeof(int));int out=0;
       for(int i=1;i<tot;i++)if(off[i])
         for(int j=off[i];j;j=next[j]){
           int y=first[j],v=second[j];
           if(sz[i]>r){ if(y&&sz[y]<=r)extra[y]++;if(v&&sz[v]<=r)extra[v]++;}
           else { if(!y||sz[y]>r)out++;if(!v||sz[v]>r)out++; }
         }
       int fo=forward(0);
       int fm=c[origin];
       int ba=out-forward(1);
       assert(ba>=0);
       f+=fo;b+=ba;u+=out;uu+=q[origin];
       p+=fo>0;pr+=ba>0;z+=c[origin];
       miss+=fm;
       zero+=fo>0&&ba==0;
   }
   printf("d=%d n=%d r=%d f %.5f b %.5f u %.4f pf %.5f pb %.5f orig %.5f fmiss %.5f bmiss %.5f fonly %.5f\n",d,n,r,f*1./reps,b*1./reps,u*1./reps,p*1./reps,pr*1./reps,uu*2./reps,miss*2./reps,(uu-z)*2./reps,zero*1./reps);fflush(stdout);
 }
}
