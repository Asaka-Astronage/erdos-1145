// For every possible new rank, exactly test whether deleting at most h incumbent
// ranks can make its addition legal, ignoring coverage. Output an outer domain.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;using P=pair<int,int>;
struct Domain{
 int k,d,t,h;vector<P> old,pts;vector<int> r,bad;vector<bool> active;
 bool reduce(int left){
  int n=-1;for(int v:bad)if(r[v]>k){n=v;break;}
  if(n<0)return true;if(!left)return false;
  vector<bool> candidate(pts.size());
  for(int i=0;i<int(pts.size());++i)if(active[i])for(int j=0;j<int(pts.size());++j)if(active[j]&&pts[i].first+pts[j].second==n)candidate[i]=candidate[j]=true;
  for(int i=0;i+1<int(pts.size());++i)if(candidate[i]){
   auto [a,b]=pts[i];active[i]=false;--r[a+b];
   for(int j=0;j<int(pts.size());++j)if(active[j]){--r[a+pts[j].second];--r[b+pts[j].first];}
   if(reduce(left-1))return true;
   for(int j=0;j<int(pts.size());++j)if(active[j]){++r[a+pts[j].second];++r[b+pts[j].first];}
   ++r[a+b];active[i]=true;
  }
  return false;
 }
 bool eligible(P p){
  pts.clear();int conflicts=0;
  for(auto u:old){
   if(u==p)return true;
   if((p.first-u.first)*(p.second-u.second)<=0)++conflicts;else pts.push_back(u);
  }
  if(conflicts>h)return false;
  pts.push_back(p);active.assign(pts.size(),true);
  fill(r.begin(),r.end(),0);bad.clear();
  for(auto [x,b]:pts)for(auto [a,y]:pts)if(++r[x+y]==k+1)bad.push_back(x+y);
  return reduce(h-conflicts);
 }
 void run(){int x,y;while(cin>>x>>y)old.emplace_back(x,y);r.resize(2*(t+d)+1);
  for(int a=0;a<=t+d;++a)for(int b=max(0,a-d);b<=min(t+d,a+d);++b)if(eligible({a,b}))cout<<a<<" "<<b<<"\n";}
};
int main(int argc,char**argv){if(argc!=5)return 2;Domain q;q.k=atoi(argv[1]);q.d=atoi(argv[2]);q.t=atoi(argv[3]);q.h=atoi(argv[4]);q.run();}
