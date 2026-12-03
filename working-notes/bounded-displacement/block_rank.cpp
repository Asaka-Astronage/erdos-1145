// Enumerate consecutive pairs of matched ranks as whole blocks.
// Type numbers use the width-two table from the preceding round.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
struct Shape {int a1,b0,b1;};
const Shape shapes[]={{1,-2,0},{1,-2,1},{1,-2,2},{1,-2,3},{1,-1,1},
 {1,-1,2},{1,-1,3},{1,0,2},{1,0,3},{1,1,3},{2,-1,0},{2,0,1},{2,1,2},
 {2,2,3},{3,0,1},{3,1,2},{3,2,3},{4,1,2},{4,2,3},{5,2,3}};
struct Search {
 int k,s,t,best,secs;
 vector<int> ids,a,b,wa,wb,counts;
 unsigned long long nodes=0;
 bool timed=false,hit=false;
 chrono::steady_clock::time_point start=chrono::steady_clock::now();
 bool add(int x,const vector<int>& side,vector<int>& trail){
    for(int y:side){trail.push_back(x+y);if(++counts[x+y]>k)return false;}
    return true;
 }
 void visit(int gap){
   ++nodes;
   if((nodes & 16383)==0 && chrono::duration<double>(chrono::steady_clock::now()-start).count()>secs){timed=true;return;}
   while(gap<=t && counts[gap])++gap;
   if(gap-1>best){best=gap-1;wa=a;wb=b;}
   if(gap>t){hit=true;return;}
   for(int id:ids){
     auto [a1,b0,b1]=shapes[id];
     int low=max(0,-b0),hi=(gap-b0)/2;
     if(!a.empty()){
       low=max({low,a.back()+2,b.back()+2-b0});
       hi=max(gap-b.front(),gap-a.front()-b0);
     }
     for(int x=low;x<=hi;++x){
       if(a.empty() && 2*x+b0>gap)continue;
       vector<int>trail;trail.reserve(4*a.size()+4);
       bool ok=add(x,b,trail)&&add(x+a1,b,trail);
       a.push_back(x);a.push_back(x+a1);
       ok=ok&&add(x+b0,a,trail)&&add(x+b1,a,trail);
       if(ok){b.push_back(x+b0);b.push_back(x+b1);visit(gap);b.pop_back();b.pop_back();}
       a.pop_back();a.pop_back();
       for(int v:trail)--counts[v];
       if(timed||hit)return;
     }
   }
 }
 static void list(const vector<int>& v){cout<<'[';for(size_t i=0;i<v.size();++i)cout<<(i?",":"")<<v[i];cout<<']';}
 void run(){best=s-1;counts.assign(2*(t+9)+1,0);visit(s);
 cout<<"{\"status\":\""<<(hit?"SAT":timed?"TIMEOUT":"EXHAUSTED")<<"\",\"K\":"<<k<<",\"s\":"<<s<<",\"target\":"<<t<<",\"best\":"<<best<<",\"nodes\":"<<nodes<<",\"types\":";list(ids);cout<<",\"A\":";list(wa);cout<<",\"B\":";list(wb);cout<<"}\n";}
};
int main(int argc,char**argv){if(argc<6)return 2;Search q;q.k=atoi(argv[1]);q.s=atoi(argv[2]);q.t=atoi(argv[3]);q.secs=atoi(argv[4]);for(int i=5;i<argc;++i){int j=atoi(argv[i]);if(j<0||j>=20)return 2;q.ids.push_back(j);}if(q.k<1||q.s<0||q.t<q.s||q.secs<1)return 2;q.run();}
