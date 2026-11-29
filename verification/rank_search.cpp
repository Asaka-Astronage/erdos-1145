// Exhaustive ordered-rank extension.  Coordinates of both sets start at zero
// after subtracting 1, and the required sums start at N0-2.
#include "rank_word.hpp"
#include <algorithm>
#include <chrono>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Clock = chrono::steady_clock;
using U64 = unsigned long long;
struct Search {
    int k, d, start, target, best, limit, branchRank, parts, part;
    U64 nodes=0, boundary=0, nodeBudget=~U64(0);
    double seconds;
    bool timed=false, hit=false;
    vector<int> a,b,wa,wb,fixedA,fixedB;
    RankWord word;
    int prefix=-1;
    bool anchorAOnly=getenv("ET_ANCHOR_A_ONLY")!=nullptr;
    void load_prefix(const char* path) {
        ifstream in(path); int size;
        if(!(in>>prefix>>size) || size<0) exit(2);
        fixedA.resize(size); for(int &x:fixedA) if(!(in>>x)) exit(2);
        if(!(in>>size) || size<0) exit(2);
        fixedB.resize(size); for(int &x:fixedB) if(!(in>>x)) exit(2);
    }
    bool matches(int x,const vector<int>& fixed,size_t index) const {
        return index<fixed.size()?x==fixed[index]:x>prefix;
    }
    vector<unsigned char> count;
    Clock::time_point began=Clock::now();
    Search(int cap,int width,int s,int t,double sec,int rank,int p,int i):
      k(cap),d(width),start(s),target(t),best(s-1),limit(t+d),
      branchRank(rank),parts(p),part(i),seconds(sec),word(width),count(2*limit+1){}
    bool legal(int x,const vector<int>& other) const {
        for(int v:other) if(count[x+v]>=k) return false;
        return true;
    }
    void alter(int x,const vector<int>& other,int delta) {
        for(int v:other) count[x+v]+=delta;
    }
    void visit(int gap,bool equal) {
        if(parts>1 && int(a.size())==branchRank && boundary++%parts!=static_cast<unsigned>(part)) return;
        if(++nodes>nodeBudget) {timed=true;return;}
        if((nodes & 65535)==0 && chrono::duration<double>(Clock::now()-began).count()>=seconds) {timed=true;return;}
        while(gap<=target && count[gap]) ++gap;
        if(a.size()>=fixedA.size() && (anchorAOnly || b.size()>=fixedB.size()) && gap-1>best) {best=gap-1;wa=a;wb=b;}
        if(gap>target) {hit=best==target;return;}
        int lastA=a.empty()?-1:a.back(), lastB=b.empty()?-1:b.back();
        int xmax=gap-(b.empty()?0:b.front()), ymax=gap-(a.empty()?0:a.front());
        // At least one next endpoint must still be small enough to fill gap.
        for(int x=lastA+1;x<=min(limit,max(xmax,ymax+d));++x) {
            int low=max(lastB+1,x-d), high=min({limit,x+d,x>xmax?ymax:limit});
            if(equal) low=max(low,x);
            if(!matches(x,fixedA,a.size()) || low>high || !legal(x,b)) continue;
            alter(x,b,1); a.push_back(x);
            for(int y=low;y<=high;++y) {
                if(a.size()==1 && x+y>gap) break;
                if(!word.accepts(b.size(),y-x) || (!anchorAOnly && !matches(y,fixedB,b.size())) || !legal(y,a)) continue;
                alter(y,a,1); b.push_back(y);
                visit(gap,equal && x==y);
                b.pop_back(); alter(y,a,-1);
                if(hit || timed) break;
            }
            a.pop_back(); alter(x,b,-1);
            if(hit || timed) break;
        }
    }
    void list(const vector<int>& v) {
        cout<<'['; for(size_t i=0;i<v.size();++i) cout<<(i?",":"")<<v[i]; cout<<']';
    }
    void run() {
        visit(start,prefix<0 && word.symmetric);
        cout<<"{\"K\":"<<k<<",\"d\":"<<d<<",\"s\":"<<start<<",\"target\":"<<target
            <<",\"prefix\":"<<prefix<<",\"split_rank\":"<<branchRank<<",\"parts\":"<<parts<<",\"part\":"<<part
            <<",\"status\":\""<<(hit?"SAT":timed?"TIMEOUT":"EXHAUSTED")
            <<"\",\"nodes\":"<<nodes<<",\"seconds\":"<<chrono::duration<double>(Clock::now()-began).count()
            <<",\"best\":"<<best<<",\"A\":";list(wa);cout<<",\"B\":";list(wb);cout<<"}\n";
    }
};
#ifndef RANK_LIBRARY
int main(int argc,char** argv){
    if(argc!=6 && argc!=7 && argc!=9) return 2;
    int k=atoi(argv[1]),d=atoi(argv[2]),s=atoi(argv[3]),t=atoi(argv[4]),seconds=atoi(argv[5]);
    int split=argc==9?atoi(argv[6]):0,p=argc==9?atoi(argv[7]):1,i=argc==9?atoi(argv[8]):0;
    if(k<1||k>250||s<0||d<0||s>t||seconds<1||p<1||i<0||i>=p||(p>1&&split<1)) return 2;
    Search solver(k,d,s,t,seconds,split,p,i);
    if(argc==7) solver.load_prefix(argv[6]);
    solver.run();
}
#endif
