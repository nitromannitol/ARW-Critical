#include <iostream>
#include <cstdio>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <random>
#include <cassert>

// Lambda=1. Counts are -1 for a sleeper, 0 for an empty site, positive for active.
// Choose the next site from a stack of sites with at least one active.
int main(int argc, char** argv){
    const int R = std::stoi(argv[1]), N=2*R+1;
    const double p=std::stod(argv[2]);
    const int seed=std::stoi(argv[3]);
    std::mt19937 engine(seed);
    std::vector<int> inside(N*N), pile;
    int volume=0, origin=R*(N+1);
    for(int i=0;i<N*N;++i) {
        int x=i%N-R, y=i/N-R;
        if(x*x+y*y<R*R){inside[i]=1;volume++;}
    }
    int offset[]={1,N,-1,-N};
    for(int trial=0;;trial++) {
        int initial=0;
        std::vector<int> h(N*N), jumps(N*N);
        for(int i=0;i<N*N;++i) if(inside[i]) {
            h[i]=i==origin?1:-(int)(engine()<p*4294967296.);
            initial+=abs(h[i]);
        }
        pile.clear();
        pile.push_back(origin);
        int lost=0;
        long long total=0;
        while(!pile.empty()){
            int i=pile.back();
            assert(h[i]>0);
            unsigned int a=engine();
            if(h[i]==1 && (a&4)==4){
                h[i]=-1;pile.pop_back();continue;
            }
            // If h[i]>=2, ineffective sleep attempts can be skipped.
            jumps[i]++;total++;
            if(--h[i]==0) pile.pop_back();
            int j=i+offset[a&3];
            if(inside[j]) {
                if(h[j]<=0) pile.push_back(j);
                h[j]=abs(h[j])+1;
            } else lost++;
        }
        assert(std::count(h.begin(),h.end(),-1)+lost==initial);
        std::cout<<"trial "<<trial<<" sites "<<volume<<" particles "<<initial<<" lost "<<lost<<" jumps "<<total<<" max "<<*std::max_element(jumps.begin(),jumps.end())<<std::endl;
        if(lost==0) continue;
        FILE* f=fopen("obj/sample.i4","wb");
        fwrite(jumps.data(),sizeof(int),N*N,f);
        fclose(f);
        break;
    }
}
