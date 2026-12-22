/* Punctured SSM in [-R,R]^d. Independent exact stationary starts, each
 * followed by a block of stationary additions. First postpone exits at every
 * smaller radius. The extra arrows have traversal times above that radius.
 * Quantify the presence of distinct incoming neighbours on shortest paths. */
#include <assert.h>
#include <stdio.h>
#include <stdint.h>
#include <math.h>
#include <string.h>
#include <stdlib.h>
#define N 300000
#define H 10
static int b[N],L[N],route[N][6],o,n,d,R,stages,f[H],stack[N],top,hold[H],next[N],loc[N],free_id,used[N],num;
static int last[N][6],dist[N],cost[N],work[N],side[N];
static uint64_t seed=11394477ULL;
static inline unsigned rng(void) {
    uint64_t x=(seed+=0x9e3779b97f4a7c15ULL);
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;
    return (unsigned)((x^(x>>31))>>32);
}
static inline int direction(void) {
    unsigned a=rng();while(d==3 && a<4)a=rng();
    return d==1?(a&1U):d==2?(a&3U):a%6;
}
static int hit[H];
static inline void jump(int i,int s) {
    int k=direction(),j=route[i][k];
    if(j<0)return;
    if(s<0){ if(j!=o)stack[top++]=j; return; }
    if(j==o){++hit[s];last[o][k^1]=s+1; return;}
    if(!used[j]){used[j]=1;work[num++]=j;}
    last[j][k^1]=s+1;
    if(L[j]<=s)stack[top++]=j;
    else{int a=free_id;free_id=next[a];loc[a]=j;next[a]=hold[L[j]];hold[L[j]]=a;}
}
static inline void finish(int s){
    while(top){
        int i=stack[--top];b[i]^=1;
        if(!b[i]){jump(i,s);jump(i,s);}
    }
}
static double shortest(int s, double *lat){
    // BFS on the arrows with levels strictly above s, backwards from the hole.
    // Among the shortest paths from the outside use the fewest meeting sites.
    int t=0,r=0;stack[t++]=o;dist[o]=1;cost[o]=0;side[o]=0;
    int best=N,dep=N,bs=N;
    while(r<t){
        int i=stack[r++];if(dist[i]>dep)break;
        int a=0;
        for(int k=0;k<2*d;k++)a+=last[i][k]>s+1;
        int c=cost[i]+(i!=o && a>1);
        for(int k=0;k<2*d;k++)if(last[i][k]>s+1){
            int j=route[i][k];assert(j>=0);
            if(L[j]>s){if(c<best)best=c;if(side[i]<bs)bs=side[i];dep=dist[i];continue;}
            int other=0;
            for(int u=0;u<2*d;u++)if(u!=(k^1))other+=last[j][u]>s+1;
            int ls=side[i]+(other>1);
            if(!dist[j]){dist[j]=dist[i]+1;stack[t++]=j;cost[j]=c;side[j]=ls;}
            else if(dist[j]==dist[i]+1){if(c<cost[j])cost[j]=c;if(ls<side[j])side[j]=ls;}
        }
    }
    for(int i=0;i<t;i++)dist[stack[i]]=0;
    assert(dep>=f[s]+1 && best<N);
    assert(bs<=best);*lat+=(double)bs/(dep-1);
    return (double)best/(dep-1);
}
static void run(int dim,int radius,int blocks,int adds){
    d=dim;R=radius; int len=2*R+1;
    n=1;for(int k=0;k<d;k++)n*=len;
    assert(n+2<N);o=n/2;stages=0;
    for(int j=1;j<=R;j*=2)f[stages++]=j;
    for(int i=0;i<n;i++){
        int h=0;
        for(int k=0,a=1;k<d;k++,a*=len){
            int v=(i/a)%len;
            route[i][2*k]=v?i-a:-1;
            route[i][2*k+1]=v+1<len?i+a:-1;
            if(abs(v-R)>h)h=abs(v-R);
        }
        L[i]=0;while(f[L[i]]<h)++L[i];
        next[i]=i+1;
    }
    free_id=1;next[n]=0;
    double sum[H][5]={{0}},sq[H][5]={{0}};
    for(int l=0;l<blocks;l++){
        for(int i=0;i<n;i++)if(i!=o){b[i]=rng()&1U;if(!b[i])jump(i,-1);}
        finish(-1);
        double block[H][5]={{0}};
        for(int a=0;a<adds;a++){
            jump(o,0);
            for(int s=0;s<stages;s++){
                while(hold[s]){
                    int u=hold[s];hold[s]=next[u];next[u]=free_id;free_id=u;
                    stack[top++]=loc[u];
                }
                finish(s);
            }
            int missing=0,total=0;
            for(int s=0;s<stages;s++)total+=hit[s];
            for(int s=stages-1;s>=0;s--){
                block[s][0]+=!!missing;block[s][1]+=missing;
                if(missing)block[s][2]+=shortest(s,&block[s][4]);
                block[s][3]+=total;
                missing+=hit[s];hit[s]=0;
            }
            while(num){int i=work[--num];used[i]=0;memset(last[i],0,sizeof last[i]);}
            memset(last[o],0,sizeof last[o]);
        }
        for(int s=0;s<stages;s++)for(int k=0;k<5;k++){
            double v=block[s][k]/adds;sum[s][k]+=v;sq[s][k]+=v*v;
        }
    }
    for(int s=0;s<stages;s++){
        printf("%d %d %d %d %d",d,R,blocks,adds,f[s]);
        for(int k=0;k<5;k++){
            double u=sum[s][k]/blocks;
            if(k==2 || k==4)printf(" %.8g",sum[s][0]?sum[s][k]/sum[s][0]:0.);
            else printf(" %.8g %.4g",u,sqrt(fmax(0.,sq[s][k]-blocks*u*u)/(blocks*(blocks-1))));
        }
        puts("");
    }
    fflush(stdout);
}
int main(void){
    puts("d R blocks sends_per_block r miss_prob SE extra_hits SE mean_meeting_fraction_given_miss full_hits SE min_side_fraction_given_miss");
    run(1,128,120,6000);
    run(2,32,120,3500);
    run(3,8,120,3000);
    run(3,16,120,3000);
    run(3,32,28,6000);
    return 0;
}
