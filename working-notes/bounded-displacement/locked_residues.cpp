// Enumerate four individual origin residues using cyclic 64-bit support masks.
// A private self channel is an asymptotic basis on the quotient, with self cap 4.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
struct Shape{int a[2],b[2];};
struct Chan{int i,j;vector<int> supp;U at[64];};
struct Test{int i,g;vector<pair<int,U>> allow;};
int mod(int v,int q){int t=v%q;return t<0?t+q:t;}
int main(int argc,char**argv){
 vector<Shape> types(20);for(auto& t:types)cin>>t.a[0]>>t.a[1]>>t.b[0]>>t.b[1];
 for(int cl=0;cl<12;++cl){
  int c[4];for(int& x:c)cin>>x;
  for(int mask=1;mask<16;++mask){
   vector<int> active;for(int i=0;i<4;++i)if(mask&(1<<i))active.push_back(i);
   int base=active[0];
  for(int q=1;q<=min(64,4*int(active.size()*active.size()));++q){
   U all=q==64?~U(0):(U(1)<<q)-1;
   vector<Chan> ch;vector<int> self;
   for(int i=0;i<4;++i)for(int j=i;j<4;++j){
    Chan w{};w.i=i;w.j=j;
    for(int a:types[c[i]].a)for(int b:types[c[j]].b)w.supp.push_back(a+b);
    for(int a:types[c[j]].a)for(int b:types[c[i]].b)w.supp.push_back(a+b);
    sort(w.supp.begin(),w.supp.end());w.supp.erase(unique(w.supp.begin(),w.supp.end()),w.supp.end());
    for(int r=0;r<q;++r)for(int h:w.supp)w.at[r]|=U(1)<<mod(h+r,q);
    if(i==j)self.push_back(ch.size());
    ch.push_back(w);
   }
   vector<Test> tests;
   for(int i:active){
    auto sat=ch[self[i]].supp;
    for(int g=sat.front()-12;g<=sat.back()+12;++g){
     if(binary_search(sat.begin(),sat.end(),g))continue;
     Test z{i,g,{}};
     for(int w=0;w<10;++w){
      if(!(mask&(1<<ch[w].i))||!(mask&(1<<ch[w].j)))continue;
      U allowed=0;
      for(int h:ch[w].supp){
       bool ok=true;for(int n:ch[w].supp)if(binary_search(sat.begin(),sat.end(),g-h+n)){ok=false;break;}
       if(ok)allowed|=U(1)<<mod(g-h,q);
      }
      if(allowed)z.allow.emplace_back(w,allowed);
     }
     tests.push_back(z);
    }
   }
   int cover=0,noprivate=0,passes=0,example[4]={};int r[4]={};
   auto span=[&](int i){return i!=base&&(mask&(1<<i))?q:1;};
   for(r[1]=0;r[1]<span(1);++r[1])for(r[2]=0;r[2]<span(2);++r[2])for(r[3]=0;r[3]<span(3);++r[3]){
    U unionmask=0,mix=0,individual[4]={};int shift[10];
    for(int w=0;w<10;++w){auto& k=ch[w];int s=r[k.i]+r[k.j];if(s>=q)s-=q;shift[w]=s;if(!(mask&(1<<k.i))||!(mask&(1<<k.j)))continue;U m=k.at[s];unionmask|=m;if(k.i!=k.j)mix|=m;else individual[k.i]=m;}
    if(unionmask!=all)continue;++cover;
    U twice=0,seen=0;for(U m:individual){twice|=m&seen;seen|=m;}
    if(q>=7 && (twice|mix)!=all)continue;++noprivate;
    bool ok=true;
    for(auto& z:tests){
     bool exists=false;for(auto [w,allowed]:z.allow){
      int v=mod(shift[w]-2*r[z.i],q);
      if((allowed>>v)&1){exists=true;break;}
     }
     if(!exists){ok=false;break;}
    }
    if(ok){++passes;copy(r,r+4,example);}
   }
   cout<<"{\"clique\":"<<cl<<",\"mask\":"<<mask<<",\"q\":"<<q<<",\"covered\":"<<cover<<",\"no_private_self\":"<<noprivate<<",\"survive\":"<<passes<<",\"example\":["<<example[0]<<","<<example[1]<<","<<example[2]<<","<<example[3]<<"]}\n";
  }
  }
 }
}
