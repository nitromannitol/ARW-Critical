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
#include <assert.h>
#define N 200
#define M 4096
#define K 21
static int n,deg,nb[N][K],st[N][M],sz[N],h[N],s1[N],s2[N],p1[N],p2[N];
static inline int unif(int m){return ((rnd()>>32)*(size_t)m)>>32;}
static inline int jump(int i,int j){if(sz[i]<=j){assert(j<M);st[i][j]=nb[i][unif(deg)];sz[i]++;}return st[i][j];}
static void go(int x,int add,int *s,int *t){
    int a[N],z=0;
    for(int i=0;i<n;i++){s[i]=h[i]+(i==x?add:0);t[i]=0;if(s[i]>=2)a[z++]=i;}
    while(z>0){
        int i=a[--z];
        while(s[i]>=2){
            s[i]-=2;
            int q=jump(i,t[i]++),r=jump(i,t[i]++);
            if(q>=0&&++s[q]==2)a[z++]=q;
            if(r>=0&&++s[r]==2)a[z++]=r;
        }
    }
}
static double av[N][6],a2[N][6];
static void trial(int X,int Y,int A,int B,int reps){
    for(int i=0;i<n;i++)for(int j=0;j<6;j++)av[i][j]=a2[i][j]=0;
    for(int b=-n*100;b<reps;b++){
        for(int i=0;i<n;i++)sz[i]=0;
        go(X,A,s1,p1);go(Y,B,s2,p2);
        if(b>=0){
            int m[N]={0};
            for(int i=0;i<n;i++)for(int j=p2[i];j<p1[i];j++){int k=st[i][j];if(k>=0)m[k]++;}
            m[X]+=A;
            for(int i=0;i<n;i++){
                int p=p1[i]-p2[i],r=p+s1[i]-s2[i],k=p>0?p:0,l=r>0?r:0;
                double cnt[6]={k,l,m[i],m[i]-k,l-k,m[i]-l};
                for(int j=0;j<6;j++)av[i][j]+=cnt[j],a2[i][j]+=cnt[j]*cnt[j];
            }
        }
        go(unif(n),1,s1,p1);
        for(int i=0;i<n;i++)h[i]=s1[i];
    }
    printf("graph n=%d  %d,%d input %d,%d\n",n,X,Y,A,B);
    for(int i=0;i<n;i++){
        printf("%2d",i);
        for(int j=0;j<6;j++){
            double u=av[i][j]/reps,sd=sqrt(fmax(a2[i][j]/reps-u*u,0)/reps);
            if(j<3)printf(" %.5f",u);
            else printf(" %+.6f %+.1f",u,sd>0?u/sd:0);
        }
        printf("\n");
    }
    fflush(stdout);
}
int main(int argc,char**argv){
    int reps=argc>=2?atoi(argv[1]):500000;
    for(int d=1;d<=2;d++)for(int l=3;l<=(d==1?9:5);l+=2) {
        deg=2*d;n=(d==1?l:l*l);
        for(int i=0;i<n;i++){
            nb[i][0]=i%l?i-1:-1;nb[i][1]=(i+1)%l?i+1:-1;
            nb[i][2]=i>=l?i-l:-1;nb[i][3]=i+l<n?i+l:-1;
        }
        trial(0,n-1,1,1,reps);
        trial(0,n-1,2,2,reps);
        trial(0,n-1,1,3,reps);
        if(d==1&&l>4)trial(1,l-2,1,1,reps);
    }
}
