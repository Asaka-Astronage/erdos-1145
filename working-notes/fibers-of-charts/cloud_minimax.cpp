// Exact finite test of the whole old cloud against the current triangular basis.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
constexpr int q=11, q2=q*q, M=q2*q2, groups=4;
vector<pair<int,int>> curve(int p, vector<int> coefficients) {
    set<pair<int,int>> pts;
    for(int x=0;x<p;++x) for(int a:coefficients) pts.emplace(x,a*x*x%p);
    return {pts.begin(),pts.end()};
}
int main(int argc,char** argv) {
    const int direction=argc>1?std::atoi(argv[1]):0;
    assert(0<=direction && direction<=q);
    set<int> cloud;
    for(int p:{5,7}) {
        auto pts=curve(p,p==5?vector<int>{1,2,3,4}:vector<int>{1,3,5});
        set<pair<int,int>> covered;
        for(auto [a,b]:pts) for(auto [c,d]:pts) covered.emplace((a+c)%p,(b+d)%p);
        assert(int(covered.size())==p*p);
        const int m=p*p*p*p;
        set<int> labels;
        for(auto [a,b]:pts) for(auto [c,d]:pts) {
            int v=a+p*(b+p*(c+p*d));
            for(int mask=0;mask<8;++mask) {
                int shift=p*(mask&1)+p*p*((mask>>1)&1)+p*p*p*((mask>>2)&1);
                labels.insert((v-shift+m)%m);
            }
        }
        for(int z=0;z<=1;++z) for(int c:labels) cloud.insert((m*(1+z)+c)%M);
    }
    // Write a group element as the low and high pairs of base-q digits.
    int add[q2][q2];
    for(int i=0;i<q2;++i) for(int j=0;j<q2;++j)
        add[i][j]=(i%q+j%q)%q+q*((i/q+j/q)%q);
    auto pts=curve(q,{1,2,5}); // 2 is a nonsquare, theta=4/3=5 (mod 11).
    int best=M,common=M,best_lam=0,best_mask=0,common_lam=0;
    int each=M,each_lam=0,each_mask=0;
    for(int lam=1;lam<q;++lam) {
        array<vector<int>,groups> rows;
        array<vector<int>,q> full;
        for(auto& row:rows)row.assign(M,0);
        for(auto& row:full)row.assign(M,0);
        for(int old:cloud) {
            int lo=old%q2,hi=old/q2;
            for(auto [a,b]:pts) {
                int first=add[lo][a+q*(b*lam%q)];
                const int y=b*lam%q;
                const int key=direction==q?y:(a+direction*y)%q;
                auto& row=full[key];
                for(auto [c,d]:pts) ++row[first+q2*add[hi][c+q*(d*lam%q)]];
            }
        }
        vector<int> values(M);
        for(int a=0;a<q;++a) for(int h=0;h<M;++h) {
            rows[a%groups][h]+=full[a][h]; values[h]+=full[a][h];
        }
        for(int mask=0;mask<(1<<groups);++mask) {
            long long mass=0;int peak=0;
            for(int h=0;h<M;++h) {
                int prev=(h+M-q*q*q)%M;
                int v=0;
                for(int g=0;g<groups;++g)v+=rows[g][mask&(1<<g)?prev:h];
                mass+=v;peak=max(peak,v);
            }
            assert(mass==1LL*cloud.size()*pts.size()*pts.size());
            if(mask==0 && peak<common){common=peak;common_lam=lam;}
            if(peak<best){best=peak;best_lam=lam;best_mask=mask;}
        }
        for(auto& row:full) {
            vector<int> del(M);
            for(int h=0;h<M;++h) del[h]=row[(h+M-q*q*q)%M]-row[h];
            row.swap(del);
        }
        int prev_mask=0;
        for(int step=0;step<(1<<q);++step) {
            int mask=step^(step>>1);
            if(step) {
                int bit=__builtin_ctz(mask^prev_mask);
                int sign=mask&(1<<bit)?1:-1;
                for(int h=0;h<M;++h) values[h]+=sign*full[bit][h];
            }
            int peak=*max_element(values.begin(),values.end());
            if(peak<each){each=peak;each_lam=lam;each_mask=mask;}
            prev_mask=mask;
        }
    }
    cout<<"old_cloud "<<cloud.size()<<" group "<<M<<" current "<<pts.size()*pts.size()<<"\n";
    cout<<"common_min "<<common<<" multiplier "<<common_lam<<"\n";
    cout<<"four_class_min "<<best<<" multiplier "<<best_lam<<" binary_mask "<<best_mask<<"\n";
    cout<<"each_x_min "<<each<<" multiplier "<<each_lam<<" binary_mask "<<each_mask<<"\n";
}
