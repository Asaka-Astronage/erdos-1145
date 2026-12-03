// Enumerate discarded subsets of an incumbent. Index eligible new rank pairs
// by minimal deletion masks, then exhaust completions in the resulting domain.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Mask=__uint128_t;
using Pt=pair<int,int>;
using Clock=chrono::steady_clock;
int pop(Mask z){return __builtin_popcountll(uint64_t(z))+__builtin_popcountll(uint64_t(z>>64));}
Mask bit(int i){return Mask(1)<<i;}
bool cross(Pt p,Pt q){return (p.first-q.first)*(p.second-q.second)<=0;}
struct Exact {
 int k,d,t,h,sec;vector<Pt> old,atoms,live,witness;vector<int> options,r,ha,hb,tag;int stamp=0;
 vector<vector<Mask>> base;map<Mask,vector<int>> by;vector<vector<Mask>> guards;set<Mask> minima,visited;
 unsigned long long drops=0,rootpossible=0,nodes=0,masks=0;bool timed=false;Clock::time_point start=Clock::now();
 bool overtime(){return chrono::duration<double>(Clock::now()-start).count()>=sec;}
 void hits(Mask del,int left){
   if(!visited.insert(del).second)return;
   for(auto z:minima)if((z&del)==z)return;
   Mask best=0;int width=1000;
   for(const auto&row:guards){
      int count=0;Mask clause=0;
      for(auto e:row)if(!(e&del)){clause|=e;if(++count>k)break;}
      if(count<=k)continue;
      if(!left||!clause)return;
      int size=pop(clause);if(size<width){width=size;best=clause;if(size==1)break;}
   }
   if(!best){
      for(auto it=minima.begin();it!=minima.end();)if((*it&del)==del)it=minima.erase(it);else ++it;
      minima.insert(del);return;
   }
   while(best){Mask z=best&-best;best-=z;hits(del|z,left-1);}
 }
 void index(){
   int m=old.size();base.resize(2*(t+d)+1);
   for(int i=0;i<m;++i)for(int j=0;j<m;++j)base[old[i].first+old[j].second].push_back(bit(i)|bit(j));
   atoms=old;
   for(int x=0;x<=t+d;++x)for(int y=max(0,x-d);y<=min(t+d,x+d);++y){
      Pt p={x,y};if(binary_search(old.begin(),old.end(),p))continue;
      Mask forced=0;for(int i=0;i<m;++i)if(cross(old[i],p))forced|=bit(i);
      if(pop(forced)>h)continue;
      map<int,vector<Mask>> extra;extra[x+y].push_back(0);
      for(int i=0;i<m;++i)if(!(forced&bit(i))){extra[x+old[i].second].push_back(bit(i));extra[y+old[i].first].push_back(bit(i));}
      guards.clear();
      for(auto &[n,v]:extra){
         for(auto a:base[n])if(!(a&forced))v.push_back(a);
         if(int(v.size())>k)guards.push_back(move(v));
      }
      minima.clear();visited.clear();hits(forced,h-pop(forced));if(minima.empty())continue;
      int id=atoms.size();atoms.push_back(p);
      for(auto z:minima){by[z].push_back(id);++masks;}
   }
 }
 bool can(Pt p)const{
   auto [x,y]=p;if(ha[x]||hb[y]||r[x+y]>=k)return false;
   for(auto [a,b]:live)if((x<a)!=(y<b)||r[x+b]>=k||r[a+y]>=k)return false;
   return true;
 }
 bool add(Pt p){
   if(!can(p))return false;
   auto [x,y]=p;
   for(auto [a,b]:live)++r[x+b];
   for(auto [a,b]:live)if(r[a+y]>=k){for(auto v:live)--r[x+v.second];return false;}
   for(auto [a,b]:live)++r[a+y];
   ++r[x+y];ha[x]=hb[y]=1;live.push_back(p);return true;
 }
 void undo(){auto [x,y]=live.back();live.pop_back();ha[x]=hb[y]=0;--r[x+y];for(auto [a,b]:live){--r[x+b];--r[a+y];}}
 bool dfs(){
   if((++nodes&16383)==0&&overtime()){timed=true;return false;}
   int gap=0;while(gap<=t&&r[gap])++gap;
   if(gap>t){witness=live;return true;}
   vector<int> available;for(int id:options)if(can(atoms[id]))available.push_back(id);
   vector<pair<int,int>> possible;
   for(int i:available){
      auto [x,y]=atoms[i];if(x+y==gap||(x<=gap&&hb[gap-x])||(y<=gap&&ha[gap-y]))possible.emplace_back(i,-1);
   }
   for(size_t a=0;a<available.size();++a)for(size_t b=0;b<a;++b){
      int i=available[a],j=available[b];auto p=atoms[i],q=atoms[j];
      if(!cross(p,q)&&(p.first+q.second==gap||q.first+p.second==gap))possible.emplace_back(i,j);
   }
   for(auto [i,j]:possible){
     if(!add(atoms[i]))continue;
     if(j<0){if(dfs())return true;}
     else if(add(atoms[j])){if(dfs())return true;undo();}
     undo();if(timed)return false;
   }
   return false;
 }
 bool leaf(Mask drop){
   ++drops;if((drops&8191)==0&&overtime()){timed=true;return false;}
   ++stamp;options.clear();
   vector<int> fresh;
   for(Mask sub=drop;;sub=(sub-1)&drop){
     auto it=by.find(sub);if(it!=by.end())for(int id:it->second)if(tag[id]!=stamp){tag[id]=stamp;fresh.push_back(id);}
     if(!sub)break;
   }
   // The complete incumbent never covers t. Even granting every incumbent
   // point, an extension must involve a new rank at this particular sum.
   bool possible=false;
   for(int i:fresh){
      auto [x,y]=atoms[i];if(x+y==t||(x<=t&&hb[t-x])||(y<=t&&ha[t-y])){possible=true;break;}
   }
   if(!possible)for(int i:fresh){for(int j:fresh)if(atoms[i].first+atoms[j].second==t){possible=true;break;}if(possible)break;}
   if(!possible)return false;
   ++rootpossible;options=fresh;
   live.clear();
   for(int i=0;i<int(old.size());++i){
      if(drop&bit(i)){options.push_back(i);ha[old[i].first]=hb[old[i].second]=0;}else live.push_back(old[i]);
   }
   fill(r.begin(),r.end(),0);for(auto p:live)for(auto q:live)++r[p.first+q.second];
   bool ok=dfs();
   if(!ok)for(int i=0;i<int(old.size());++i)if(drop&bit(i))ha[old[i].first]=hb[old[i].second]=1;
   return ok;
 }
 bool enumerate(int j,int left,Mask drop){
   if(!left)return leaf(drop);
   for(int i=j;i<=int(old.size())-left;++i){if(enumerate(i+1,left-1,drop|bit(i)))return true;if(timed)return false;}
   return false;
 }
 void run(){
   int x,y;while(cin>>x>>y)old.emplace_back(x,y);sort(old.begin(),old.end());
   if(old.size()>=128||old.size()<size_t(h))exit(2);
   index();tag.resize(atoms.size());r.resize(2*(t+d)+1);ha.resize(t+d+1);hb.resize(t+d+1);
   for(auto [a,b]:old)ha[a]=hb[b]=1;
   bool ok=enumerate(0,h,0);sort(witness.begin(),witness.end());
   cout<<"{\"K\":"<<k<<",\"d\":"<<d<<",\"T\":"<<t<<",\"h\":"<<h<<",\"domain\":"<<atoms.size()<<",\"minimal_masks\":"<<masks<<",\"deletions\":"<<drops<<",\"possible\":"<<rootpossible<<",\"nodes\":"<<nodes<<",\"seconds\":"<<chrono::duration<double>(Clock::now()-start).count()<<",\"status\":\""<<(ok?"SAT":timed?"TIMEOUT":"UNSAT")<<"\",\"A\":[";
   for(size_t i=0;i<witness.size();++i)cout<<(i?",":"")<<witness[i].first;
   cout<<"],\"B\":[";for(size_t i=0;i<witness.size();++i)cout<<(i?",":"")<<witness[i].second;cout<<"]}\n";
 }
};
int main(int argc,char**argv){if(argc!=6)return 2;Exact s;s.k=atoi(argv[1]);s.d=atoi(argv[2]);s.t=atoi(argv[3]);s.h=atoi(argv[4]);s.sec=atoi(argv[5]);s.run();}
