#include <algorithm>
#include <iostream>
#include <vector>
#include <random>
#include <array>
#include <cstdlib>
#include <cmath>
using namespace std;
using A=array<int,40>;
mt19937_64 rng(734171);
uint64_t rr(){return rng();}
int n,L,x,den;
int nbr[40][16];
struct Jump {
  vector<int> row[40];
  void reset(){for(int i=0;i<n;++i)row[i].clear();}
  int step(int i,int t){
    auto &v=row[i];if((int)v.size()<=t)v.push_back(nbr[i][rr()%den]);return v[t];
  }
} arrows;
int run(A &pile,A &q,int cut){
 int out=0;
 while(true){
   bool done=true;
   for(int i=0;i<n;++i){
     while(i!=cut && pile[i]>=2){
       pile[i]-=2;done=false;
       for(int k=0;k<2;++k){
          int j=arrows.step(i,q[i]++); if(j==cut)++out;
          if(j>=0&&j!=cut) pile[j]++;
       }
     }
   }
   if(done)return out;
 }
}
struct Stat{
 double t=0,s=0; long long count=0;
 void add(double a){t+=a;s+=a*a;count++;}
 double mean(){return t/count;}
 double error(){return sqrt(max(0.,(s-t*t/count)/(count-1)/count));}
};
void trial(int M,int typ, int code){

 int d=1; n=L=5; x=0; den=8;
 for(int i=0;i<n;i++)for(int j=0;j<den;j++) nbr[i][j]=-1;
 if(typ==0) {
   for(int i=0;i<n;i++){
      int j=(i+1+rr()%(n-1))%n,k=(i+1+rr()%(n-1))%n; int w=rr()%9;
      for(int a=0;a<(i==2?6:8);a++)nbr[i][a]=(a<w?j:k);
   }
   int reach=4;for(int a=0;a<n;a++)for(int i=0;i<n;i++)for(int j=0;j<den;j++)if(nbr[i][j]>=0&&(reach>>nbr[i][j]&1))reach|=1<<i;
   if(reach!=31)return;
 }else {
   int p[8]={};
   for(int a=0;a<30;a++){
      int i=rr()%n,j=rr()%n;
      if(i==j||p[i]==8||p[j]==8)continue;
      nbr[i][p[i]++]=j;nbr[j][p[j]++]=i;
   }
   if(*min_element(p,p+n)==8)return;
   int reach=1;for(int a=0;a<n;a++)for(int i=0;i<n;i++)for(int j=0;j<den;j++)if(nbr[i][j]>=0&&(reach>>nbr[i][j]&1))reach|=1<<i;
   if(reach!=31)return;
 }
 A h={};for(int j=1;j<n;++j)h[j]=int(rr()%5)-2;
 if(typ>=2){h={};h[1]=1; h[2]=-1;}
 constexpr int B=6;
 int pad=256;
 int steps=1024;
 Stat obs[2*B+1][4],co;
 for(int k=0;k<M;++k){
   A pile={},raw={}; arrows.reset();
   for(int i=0;i<n;++i) if(i!=x){
     if(rr()&1)pile[i]++;else {int j=nbr[i][rr()%den];if(j>=0&&j!=x)pile[j]++;}
   }
   run(pile,raw,x); arrows.reset(); A other=pile, a={},b={};
   for(int i=0;i<n;++i) if(i!=x) {pile[i]+=max(0,h[i]);other[i]+=max(0,-h[i]);}
   int u=run(pile,a,x),v=run(other,b,x);
   int du=0,dv=0;
   double sums[2*B+1][4]={};
   double cv=0;
   for(int j=-pad;j<steps;j++){
     int t=nbr[x][rr()%den],r=nbr[x][rr()%den];
     if(t>=0) {pile[t]++;other[t]++;}
     if(r>=0) {pile[r]++;other[r]++;}
     int e=run(pile,a,x),f=run(other,b,x);
     du=max(0,du+e-2);dv=max(0,dv+f-2);
     u+=e;v+=f;
     if(j<0)continue;
     cv+=(e-f)*(e-f);
     if(du==dv)continue;
     for(int z=-B;z<=B;++z){
        int c=u-v+z,m=c+dv-du;
        double *p=sums[z+B];
        p[0]+=abs(m)-abs(c);
        p[1]+=max(m,0)-max(c,0);
        p[2]+=max(-m,0)-max(-c,0);
        p[3]+=m*m-c*c;
     }
   }
   for(int iz=0;iz<=2*B;++iz)for(int b=0;b<4;b++)obs[iz][b].add(sums[iz][b]/steps);
   co.add(cv/steps);
 }
 cout<<typ<<" "<<code<<" ";for(int i=0;i<n;i++){for(int j=0;j<den;j++)cout<<nbr[i][j]+1;cout<<".";}cout<<" ";cout<<L<<"^"<<d<<" x="<<x<<" den="<<den<<" h=";
 for(int j=0;j<n;++j)cout<<h[j]<<",";
 cout<<" c2 "<<co.mean()<<" quad "<<obs[B][3].mean()<<" zq "<<obs[B][3].mean()/obs[B][3].error();
 cout<<" at0 "<<obs[B][0].mean()<<" z0 "<<obs[B][0].mean()/obs[B][0].error();
 double best=-1e12,lo=1e12,win=0,winm=0,loss=0;int wi=100;
 for(int z=-B;z<=B;++z){
   int side=z>0?2:(z==0?0:1);
   auto a=obs[z+B][side];
   if(a.error()==0)continue;
   double score=a.mean()/a.error();
   if(score>best){best=score;win=z;winm=a.mean();}
   if(score<lo){lo=score;loss=z;}
 }
 cout<<" best "<<best<<" shift "<<win<<" delta "<<winm<<" worst "<<lo<<" shift "<<loss<<"\n";
}

int main(int argc,char **argv){
 int M=atoi(argv[1]), typ=atoi(argv[2]);
 for(int code=atoi(argv[3]);code<atoi(argv[4]);code++){
   rng.seed(7382134+code);trial(M,typ,code);
 }
}
