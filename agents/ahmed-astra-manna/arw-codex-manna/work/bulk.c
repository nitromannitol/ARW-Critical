/* Independent finite SSM sampler. Keep fair bits, route excess, then topple pairs.
   One record per whole pile, including for the spatial averages. */
#include <stdio.h>
#include <stdint.h>
#include <math.h>
static uint64_t state=931957027ULL, pool;
static int avail;
static inline unsigned bit(void) {
    if(!avail){
        uint64_t x=(state+=0x9e3779b97f4a7c15ULL);
        x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
        x=(x^(x>>27))*0x94d049bb133111ebULL;
        pool=x^(x>>31);avail=64;
    }
    unsigned b=pool&1U;pool>>=1;--avail;return b;
}
static inline int dest(int i){return i-1+2*(int)bit();}
static void run(int n,int reps){
    int b[1024],q[1024]; double S[6]={0},D[6]={0},m3=0.,m4=0.;
    for(int j=0;j<reps;j++){
        int l=0;
        for(int i=0;i<n;i++){b[i]=bit();if(!b[i])q[l++]=dest(i);}
        while(l){
            int i=q[--l];
            if(i<0||i>=n)continue;
            if(b[i]){b[i]=0;q[l++]=dest(i);q[l++]=dest(i);}
            else b[i]=1;
        }
        int mid=(n-2)/2; double Y[]={!b[mid]&&!b[mid+1],b[mid]&&b[mid+1],0.,0.,0.,0.};
        for(int i=n/4;i<3*n/4-1;i++){Y[2]+=!b[i]&&!b[i+1];Y[3]+=b[i]&&b[i+1];}
        for(int i=0;i<n-1;i++)Y[4]+=!b[i]&&!b[i+1];
        for(int i=0;i<n;i++)Y[5]+=b[i];
        Y[2]/=(n/2-1);Y[3]/=(n/2-1);Y[4]/=(n-1);Y[5]/=n;
        double a=Y[4];m3+=a*a*a;m4+=a*a*a*a;
        for(int i=0;i<6;i++){S[i]+=Y[i];D[i]+=Y[i]*Y[i];}
    }
    printf("%d %d",n,reps);
    for(int i=0;i<6;i++){double u=S[i]/reps, sd=sqrt((D[i]-u*S[i])/(reps-1));printf(" %.9g %.5g",u,sd/sqrt(reps));}
    double c=S[4]/reps;
    double fourth=(m4-4*c*m3+6*c*c*D[4])/reps-3*c*c*c*c;
    printf(" sd_full_00 %.6g m4 %.7g n2_m4 %.7g\n",sqrt((D[4]-S[4]*S[4]/reps)/(reps-1)),fourth,n*n*fourth);fflush(stdout);
}
int main(void){
    puts("n reps midpoint00 midpoint11 middlehalf00 middlehalf11 full00 density (each followed by SE)");
    run(8,400000);run(16,160000);run(32,90000);run(64,50000);run(128,14000);run(256,4500);run(512,1000);return 0;
}
