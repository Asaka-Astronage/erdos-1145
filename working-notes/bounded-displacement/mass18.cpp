// Exhaust the cross-channel parity patterns of mass 8. For a uniform
// order-two light type, allow EVERY split of the projected heavy square.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
struct T{int a[2],b[2];};using Row=vector<int>;using Sparse=vector<pair<int,int>>;
Sparse support(const Row& v){Sparse p;for(int i=0;i<int(v.size());++i)if(v[i])p.emplace_back(i,v[i]);return p;}
Row square(const Row& v){int q=v.size();Row y(q);auto s=support(v);for(auto [i,a]:s)for(auto [j,b]:s)y[(i+j)%q]+=a*b;return y;}
struct Kind{int i,j,ss=0;Sparse hh,hl,ll;};
struct Check{
 int q,mode;bool diagonal_test=false;vector<Kind> kinds;unsigned long long profiles=0,trials=0,bounded=0,good=0;
 Row bestD,bestC;int ti=-1,tj=-1;long long best=-10000000;
 bool add(Row& y,const Sparse& a,const Sparse& b){
    for(auto [i,u]:a)for(auto [j,v]:b){int z=i+j;if(z>=q)z-=q;if((y[z]+=u*v)>4)return false;}
    return true;
 }
 void test(const Row& d,const Row& c,const Row& l){
    if(diagonal_test&&mode==2)for(int j=0;j<q/2;++j)if(c[j]&&!d[(2*j)%q])return;
    ++profiles;auto a=support(d),b=support(c),z=support(l);Row y(q);
    for(auto& k:kinds){
      ++trials;fill(y.begin(),y.end(),0);
      if(!add(y,z,k.ll)||!add(y,a,k.hh)||!add(y,b,k.hl)||*min_element(y.begin(),y.end())==0)continue;
      ++bounded;int ss=0,m=0;for(int n:y){ss+=n*n;m+=n;}if(m!=144)exit(3);
      long long num=36LL*(1LL*q*ss-m*m)-1LL*k.ss*q*m;if(num>=0)++good;
      if(num>best){best=num;ti=k.i;tj=k.j;bestD=d;bestC=c;}
    }
 }
 void split(const Sparse& p,int pos,Row& d,const Row& c,const Row& l){
    if(pos==int(p.size())){test(d,c,l);return;}
    auto [j,n]=p[pos];for(int i=0;i<=n;++i){d[j]=i;d[j+q/2]=n-i;split(p,pos+1,d,c,l);}
 }
 void build2(const Row& z){
    Row b=square(z);for(int& x:b){if(x%2)return;x/=2;}
    Row d(q),c(q),l(q);l[0]=l[q/2]=1;for(int i=0;i<q;++i)c[i]=z[i%(q/2)];
    split(support(b),0,d,c,l);
 }
 void build1(const Row& v){Row d=square(v);for(int&x:d){if(x%8)return;x/=8;}Row l(q);l[0]=2;test(d,v,l);}
 void run(){
   int r=mode==1?q:q/2,orbit=q/4,cosets=orbit;
   // In the full group an odd orbit has four points, in the quotient it has two.
   for(int a=0;a<cosets;++a){
      Row v(r);for(int j=a;j<r;j+=orbit)++v[j];
      if(mode==1)for(int x=0;x<r;++x)for(int y=x;y<r;++y){v[x]+=2;v[y]+=2;build1(v);v[y]-=2;v[x]-=2;}
      if(mode==2)for(int x=0;x<r;++x){v[x]+=2;build2(v);v[x]-=2;}
      for(int b=a+1;b<cosets;++b){
         for(int j=b;j<r;j+=orbit)++v[j];
         if(mode==1)build1(v);else build2(v);
         for(int j=b;j<r;j+=orbit)--v[j];
      }
   }
   cout<<"{\"q\":"<<q<<",\"light_support\":"<<mode<<",\"profiles\":"<<profiles<<",\"trials\":"<<trials<<",\"bounded\":"<<bounded<<",\"passing\":"<<good<<",\"best_num\":"<<best<<",\"types\":["<<ti<<","<<tj<<"],\"heavy_self\":[";
   for(size_t i=0;i<bestD.size();++i)cout<<(i?",":"")<<bestD[i];cout<<"],\"mixed\":[";
   for(size_t i=0;i<bestC.size();++i)cout<<(i?",":"")<<bestC[i];cout<<"]}\n"<<flush;
 }
};
int main(int argc,char**argv){
 if(argc!=3&&argc!=4)return 2;vector<T> ts(20);for(auto&v:ts)cin>>v.a[0]>>v.a[1]>>v.b[0]>>v.b[1];
 set<pair<int,int>> pairs;for(int h=0;h<12;++h){int c[4];for(int&i:c)cin>>i;for(int i:c)for(int j:c)if(i!=j)pairs.insert({i,j});}
 for(int q=atoi(argv[1]);q<=atoi(argv[2]);q+=4)for(int mode:{1,2}){
   Check w;w.q=q;w.mode=mode;w.diagonal_test=(argc==4);
   auto kernel=[&](T x,T y){Row s(q);for(int a:x.a)for(int b:y.b)++s[(a+b+q)%q];for(int a:y.a)for(int b:x.b)++s[(a+b+q)%q];return support(s);};
   for(auto [i,j]:pairs){
      Kind k;k.i=i;k.j=j;int ds[7]={};
      for(int a:ts[i].a)for(int b:ts[i].b)ds[a-b+3]+=2;for(int a:ts[j].a)for(int b:ts[j].b)++ds[a-b+3];
      for(int z:ds)k.ss+=z*z;k.hh=kernel(ts[i],ts[i]);k.hl=kernel(ts[i],ts[j]);k.ll=kernel(ts[j],ts[j]);w.kinds.push_back(k);
   }w.run();
 }
}
