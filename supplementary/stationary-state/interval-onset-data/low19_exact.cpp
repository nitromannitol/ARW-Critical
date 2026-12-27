// Independent exact integer calculation for the lower test at 19/100.
// Multiplies the substochastic matrix by a common denominator.
// Compile with g++ -std=c++17 -O3. Run with no arguments.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
#include <boost/multiprecision/cpp_int.hpp>
using namespace std;
using namespace boost::multiprecision;
using Z=uint512_t;
constexpr int cap=11, N=cap+1, pairs=N*N;
using Message=array<unsigned char,N>;

Z power(Z b,int n){
    Z out=1;
    for(int i=0;i<n;++i)out*=b;
    return out;
}
unsigned choose(int n,int k){
    unsigned w=1;
    for(int i=1;i<=k;++i)w=(w*(n-i+1))/i;
    return w;
}
int main() {
    // Build all response tables with at most two strict increases.
    map<Message,int> lookup;
    vector<Message> messages;
    auto keep=[&](Message v){lookup[v]=messages.size();messages.push_back(v);};
    keep(Message{});
    for(int i=1;i<=cap;++i)for(int h=1;h<=cap;++h){
        Message v{};
        fill(v.begin()+i,v.end(),h);keep(v);
        for(int j=i+1;j<=cap;++j)for(int k=h+1;k<=cap;++k){
            Message w=v;fill(w.begin()+j,w.end(),k);keep(w);
        }
    }
    int S=messages.size();
    assert(S==3147 && messages[0][cap]==0);
    // The initial left-right counts have a negative multinomial distribution.
    // Get censored boundary probabilities by subtracting from marginals.
    const Z D0=power(100,2*cap-1)*power(73,cap);
    array<Z,pairs> prob{}; Z remainder=D0;
    for(int a=0;a<cap;++a){
        Z margin=46*power(27,a)*(D0/power(73,a+1));
        for(int b=0;b<cap;++b){
            Z p=46*choose(a+b,a)*power(27,a+b)*(D0/power(100,a+b+1));
            assert(p<=margin && p<=remainder);
            prob[N*a+b]=p;
            margin-=p;remainder-=p;
        }
        assert(margin*2<=remainder);
        prob[N*a+cap]=prob[N*cap+a]=margin;remainder-=margin*2;
    }
    prob[pairs-1]=remainder;

    // On adding an option with supply u and amount r, recompute the output
    // function pointwise at every possible input.
    vector<array<int,pairs>> update(S);
    for(int i=0;i<S;++i)for(int u=0;u<=cap;++u)for(int r=0;r<=cap;++r){
        Message f=messages[i];
        if(!u){update[i][u*N+r]=-1;continue;}
        for(int v=1;v<=cap;++v) if(v>=u && f[v]<r)f[v]=r;
        // If there are three rises, remove the last rise.
        if(lookup.count(f)==0){
            int last=cap;
            while(f[last]==f[last-1])--last;
            int prev=f[last-1];
            fill(f.begin()+last,f.end(),prev);
        }
        update[i][u*N+r]=lookup.at(f);
    }
    Z D=D0*power(238,2*cap);
    assert(D<(Z(1)<<400)); // all probabilities and partial sums fit in Z
    vector<vector<pair<int,Z>>> rows;
    vector<Z> prev(S*pairs),next(S*pairs),dest(S);
    vector<int> active,queued;
    for(auto &old:messages){
        if(rows.size()%500==0)cerr<<"row "<<rows.size()<<endl;
        for(int a=0;a<pairs;++a){
            prev[a]=prob[a];active.push_back(a);
        }
        for(int k=1;k<=2*cap;++k){
            auto send=[&](int ix,const Z& w,unsigned num){
                if(!next[ix])queued.push_back(ix);
                next[ix]+=w*num;
            };
            for(int code:active){
                int i=code/pairs,a=(code%pairs)/N,b=code%N;
                for(int dir=0;dir<=1;++dir){
                    int l=min(cap,a+dir),r=min(cap,b+1-dir);
                    int pairIdx=l*N+r;
                    send(i*pairs+pairIdx,prev[code],100);
                    int need=max(0,k-old[l]);
                    int target=need>cap?i:update[i][N*need+r];
                    if(target>=0)send(target*pairs+pairIdx,prev[code],19);
                }
                prev[code]=0;
            }
            active.clear();active.swap(queued);prev.swap(next);
        }
        for(int code:active){
            dest[code/pairs]+=prev[code];prev[code]=0;
        }
        active.clear();
        rows.emplace_back();
        Z total=0;
        for(int j=0;j<S;++j)if(dest[j]){
            total+=dest[j];rows.back().emplace_back(j,dest[j]);dest[j]=0;
        }
        assert(total<=D);
    }
    cout<<"order "<<S<<", denominator "<<D<<endl;
    vector<cpp_int> h(S,1),g(S,0);
    for(int t=1;t<=6;++t){
        cpp_int worst=0; int where=-1;
        for(int i=0;i<S;++i){
            cpp_int w=0;
            for(auto &[j,v]:rows[i]) w+=h[j]*v;
            cpp_int den=h[i]*D*8793981;
            cpp_int mult=(w*9500000*1000000000+den-1)/den;
            if(mult>worst){worst=mult;where=i;}
            g[i]=w;
        }
        cout<<"power "<<t<<" maximal ratio in billionths "<<worst<<" at row "<<where<<endl;
        if(t==6 && worst>=1000000000)return 1;
        h.swap(g);
    }
    cout<<"Exact arithmetic confirms the strict lower bound."<<endl;
}

