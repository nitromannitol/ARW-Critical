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
int main(int argc,char**argv){
 int M=atoi(argv[1]); x=atoi(argv[2]); L=atoi(argv[3]); int d=atoi(argv[4]); den=atoi(argv[5]);n=1;
 for(int j=0;j<d;j++)n*=L; A h={};
 for(int i=0;i<n;i++){
   for(int a=0;a<den;++a)nbr[i][a]=-1;
   for(int j=0,r=1;j<d;j++,r*=L){if((i/r)%L>0)nbr[i][2*j]=i-r;if((i/r)%L<L-1)nbr[i][2*j+1]=i+r;}
   if(i+6<argc)h[i]=atoi(argv[6+i]);
 }

 constexpr int B=6;
 int pad=128;
 int steps=4096;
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
        p[0]+=(m>0?1:(m<0?-1:0))*(dv-du);
        p[1]+=(m>0)*(dv-du);
        p[2]+=(m<0)*(du-dv);
        p[3]+=m*(dv-du);
     }
   }
   for(int iz=0;iz<=2*B;++iz)for(int b=0;b<4;b++)obs[iz][b].add(sums[iz][b]/steps);
   co.add(cv/steps);
 }
 cout<<L<<"^"<<d<<" x="<<x<<" den="<<den<<" h=";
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
