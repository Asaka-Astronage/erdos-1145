// Exhaust all 7*19*53 common translations in the three-stage integer model.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <vector>

using Counts = std::vector<uint16_t>;
struct Stage {
    int x;
    std::vector<int> a, b;
};
constexpr int p = 8, q = 5, lifts = 28;

Stage stage(int m, const std::vector<int>& basis, int tag, int phase) {
    Stage s{p*q*m, {}, {}};
    int step=1;
    while (step*step*p*q<m) ++step;
    for (int x=0;x<q;++x) {
        std::vector<int> ys;
        for (int y=0;y<p;++y) if (q*y/p==x) ys.push_back(y);
        for (int c:basis) {
            int center=s.x+tag+p*q*((c+step*x+phase)%m);
            for (int i=0;i<int(ys.size());++i) {
                s.a.push_back(center+p*x+i);
                s.b.push_back(center+q*ys[i]);
            }
        }
    }
    return s;
}

void add_lifts(std::vector<int>& counts, int stride) {
    // Convolution by 1 + T^stride + ... + T^(lifts*stride).
    int end=(lifts+1)*stride;
    for (int i=int(counts.size())-1;i>=end;--i) counts[i]-=counts[i-end];
    for (int i=stride;i<int(counts.size());++i) counts[i]+=counts[i-stride];
}

Counts convolve(const Stage& a, const Stage& b, bool both, int length) {
    std::vector<int> vals(length);
    for (int x:a.a) for (int y:b.b) ++vals[x+y];
    if (both) for (int x:b.a) for (int y:a.b) ++vals[x+y];
    add_lifts(vals,a.x);add_lifts(vals,b.x);
    long long expected=1LL*a.a.size()*b.b.size()*(lifts+1)*(lifts+1)*(both?2:1);
    assert(std::accumulate(vals.begin(),vals.end(),0LL)==expected);
    assert(*std::max_element(vals.begin(),vals.end())<=std::numeric_limits<uint16_t>::max());
    return Counts(vals.begin(),vals.end());
}

int main() {
    std::array<int,3> mod;
    std::array<std::vector<Stage>,3> st;
    for (int i=0;i<3;++i) {
        int count; std::cin >> mod[i] >> count;
        std::vector<int> b(count); for (auto& v:b) std::cin>>v;
        for (int h=0;h<mod[i];++h) st[i].push_back(stage(mod[i],b,2*i,h));
    }
    const int length=2*((lifts+2)*p*q*mod[2]+10)+1;
    std::array<std::vector<Counts>,3> same;
    std::array<std::array<std::vector<Counts>,3>,3> cross;
    for (int i=0;i<3;++i) {
        for (auto& s:st[i]) same[i].push_back(convolve(s,s,false,length));
        for (int j=i+1;j<3;++j)
            for (auto& s:st[i]) for (auto& t:st[j])
                cross[i][j].push_back(convolve(s,t,true,length));
    }
    int best=INT32_MAX, largest=0, best_cross=INT32_MAX;
    std::array<int,3> win{}, lost{}, win_cross{};
    std::map<int,int> histogram;
    for (int i=0;i<mod[0];++i) for (int j=0;j<mod[1];++j) {
        std::vector<int> total01(length);
        auto& c01=cross[0][1][i*mod[1]+j];
        for (int n=0;n<length;++n) total01[n]=same[0][i][n]+same[1][j][n]+c01[n];
        for (int k=0;k<mod[2];++k) {
            const auto& c02=cross[0][2][i*mod[2]+k];
            const auto& c12=cross[1][2][j*mod[2]+k];
            const auto& s2=same[2][k];
            int peak=0,cpeak=0;
            for (int n=0;n<length;++n) {
                int c=c02[n]+c12[n];
                peak=std::max(peak,total01[n]+s2[n]+c);
                cpeak=std::max(cpeak,c01[n]+c);
            }
            if (i==0 && j==0 && k==0) std::cout<<"zero "<<peak<<" cross "<<cpeak<<"\n";
            ++histogram[peak];
            if (peak<best) {best=peak;win={i,j,k};}
            if (peak>largest) {largest=peak;lost={i,j,k};}
            if (cpeak<best_cross) {best_cross=cpeak;win_cross={i,j,k};}
        }
    }
    auto show=[](const char* key,int val,const std::array<int,3>& phases) {
        std::cout<<key<<" "<<val<<" with "<<phases[0]<<" "<<phases[1]<<" "<<phases[2]<<"\n";
    };
    show("min_total",best,win); show("max_total",largest,lost); show("min_cross",best_cross,win_cross);
    int accum=0,target=(mod[0]*mod[1]*mod[2]+1)/2;
    for (auto [peak,num]:histogram) {
        accum+=num;
        if (accum>=target) {std::cout<<"median_total "<<peak<<"\n";break;}
    }
    std::cout<<"combinations "<<mod[0]*mod[1]*mod[2]<<" attaining_min "<<histogram[best]<<"\n";
}
