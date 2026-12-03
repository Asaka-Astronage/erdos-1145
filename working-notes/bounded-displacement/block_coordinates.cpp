// Independent coordinate-membership decision. A partial two-rank component
// must agree on every already visited coordinate with one of the supplied shapes.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;using Clock=chrono::steady_clock;
struct Coord{
 int s,t,sec,na=0,nb=0;vector<array<int,4>> types;
 vector<int>a,b,r;unsigned long long nodes=0;bool timeout=false;
 Clock::time_point start=Clock::now();
 bool fits(int k,int x)const{
  for(auto ty:types){
    int u=2*k<na?a[2*k]-ty[0]:b[2*k]-ty[2];
    bool ok=true;
    for(int side=0;side<2;++side)for(int h=0;h<2;++h){
      int n=side?nb:na,idx=2*k+h,pred=u+ty[2*side+h];
      if(idx<n){if((side?b:a)[idx]!=pred)ok=false;}
      else if(pred<=x)ok=false;
    }
    if(ok)return true;
  }
  return false;
 }
 bool visit(int x,int g){
  if((++nodes&32767)==0 && chrono::duration<double>(Clock::now()-start).count()>sec){timeout=true;return false;}
  while(g<=t && r[g])++g;
  if(g>t && na==nb && !(na%2))return true;
  if(x>t+6 || (g<x && g<=t))return false;
  int first=min(na,nb)/2;
  for(int mask=0;mask<4;++mask){
    bool aa=mask&1,bb=mask&2,ok=true;
    if(aa && na && !(na%2) && x-a[na-1]<2)continue;
    if(bb && nb && !(nb%2) && x-b[nb-1]<2)continue;
    if(aa)a[na++]=x;
    if(bb)b[nb++]=x;
    for(int k=first;k<(max(na,nb)+1)/2;++k)if(!fits(k,x)){ok=false;break;}
    if(ok){
       if(aa)for(int j=0;j<nb-bb;++j)if(++r[x+b[j]]>4)ok=false;
       if(bb)for(int i=0;i<na;++i)if(++r[a[i]+x]>4)ok=false;
       if(ok && (x<s||x>t||r[x]) && visit(x+1,g))return true;
       if(bb)for(int i=0;i<na;++i)--r[a[i]+x];
       if(aa)for(int j=0;j<nb-bb;++j)--r[x+b[j]];
    }
    if(aa)--na;if(bb)--nb;if(timeout)break;
  }
  return false;
 }
 void run(){a.resize(t+8);b.resize(t+8);r.resize(2*(t+7)+1);bool sat=visit(0,s);
 cout<<"{\"s\":"<<s<<",\"target\":"<<t<<",\"status\":\""<<(sat?"SAT":timeout?"TIMEOUT":"UNSAT")<<"\",\"nodes\":"<<nodes<<",\"seconds\":"<<chrono::duration<double>(Clock::now()-start).count()<<"}\n";}
};
int main(int argc,char**argv){if(argc!=4)return 2;Coord v;v.s=atoi(argv[1]);v.t=atoi(argv[2]);v.sec=atoi(argv[3]);array<int,4>shape;while(cin>>shape[0]>>shape[1]>>shape[2]>>shape[3])v.types.push_back(shape);if(v.types.empty()||v.s<0||v.t<v.s||v.sec<1)return 2;v.run();}
