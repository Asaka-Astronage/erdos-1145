// Uniform second enumeration, without a split by type weights.
// One four-subgroup measure of mass two plus three unit atoms, or
// two such measures plus one unit atom. Multiply periodic and atomic parts.
#include <algorithm>
#include <array>
#include <iostream>
using namespace std;
using Shape=array<int,4>;
struct P{int id,phase;};
int main(){Shape t[20];for(auto&s:t)for(auto&x:s)cin>>x;
 unsigned long long examined=0,covered=0,passed=0;
 for(int cnum=0;cnum<12;++cnum){
 int c[4];for(int&i:c)cin>>i;
 auto check=[&](P *h,int nh,P*p,int np){
  ++examined;int base[17]={};
  auto mul=[&](P a,P b,int w){for(int i=0;i<2;++i)for(int j=2;j<4;++j){int z=(a.phase+b.phase+t[a.id][i]+t[b.id][j]+17)%17;base[z]+=w;}};
  for(int i=0;i<nh;++i){for(int j=0;j<nh;++j)mul(h[i],h[j],2);for(int j=0;j<np;++j){mul(h[i],p[j],1);mul(p[j],h[i],1);}}
  for(int v:base)if(v>4)return;
  int out[68];for(int i=0;i<68;++i)out[i]=base[i%17];
  for(int i=0;i<np;++i)for(int j=0;j<np;++j)for(int a=0;a<2;++a)for(int b=2;b<4;++b){
    int z=(p[i].phase+p[j].phase+t[p[i].id][a]+t[p[j].id][b]+68)%68;if((out[z]+=2)>4)return;
  }
  int sq=0;for(int v:out){if(!v)return;sq+=v*v;}++covered;int w[20]={},ds[7]={};
  for(int i=0;i<nh;++i)w[h[i].id]+=2;for(int i=0;i<np;++i)++w[p[i].id];
  for(int ty:c)for(int a=0;a<2;++a)for(int b=2;b<4;++b)ds[t[ty][a]-t[ty][b]+3]+=w[ty];
  int ss=0;for(int d:ds)ss+=d*d;if(100LL*(68*sq-200*200)>=1LL*ss*68*200)++passed;
 };
 for(int a:c){
  P h[2]={{a,0},{0,0}},p[3];
  for(int b:c)for(int x=0;x<17;++x){h[1]={b,x};for(int j:c)for(int y=0;y<17;++y){p[0]={j,y};check(h,2,p,1);}}
  for(int i:c)for(int j:c)for(int k:c)if(i<=j&&j<=k)
   for(int x=0;x<17;++x)for(int y=0;y<68;++y)for(int z=0;z<68;++z){p[0]={i,x};p[1]={j,y};p[2]={k,z};check(h,1,p,3);}
 }
 }cout<<"{\"period\":68,\"placements\":"<<examined<<",\"covered\":"<<covered<<",\"passing\":"<<passed<<"}\n";
}
