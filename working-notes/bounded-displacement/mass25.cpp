// Mass 25 at a specified period, for weight patterns containing a singleton.
// A list contains doubled origin weights; the raw aggregate convolution must
// be twice each output coefficient. Abandon a row on its first over-cap.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
struct Shape{int a[2],b[2];};
struct Scan{
 int q,mode,cl,i,j,k,l;vector<Shape> t;using Item=array<int,3>;
 unsigned long long n=0,ok=0,pass=0;int best=-99999999;vector<Item> arg;
 void test(vector<Item> e){
  ++n;int a[30],b[30],w[30],na=0,tot=0;
  for(auto [type,x,v]:e){for(int h=0;h<2;++h){a[na]=(x+t[type].a[h]+q)%q;b[na]=(x+t[type].b[h]+q)%q;w[na++]=v;}tot+=v;}
  if(tot!=10)exit(3);unsigned char y[256]={};
  for(int u=0;u<na;++u)for(int v=0;v<na;++v){int z=a[u]+b[v];if(z>=q)z-=q;if((y[z]+=w[u]*w[v])>8)return;}
  int sq=0;for(int h=0;h<q;++h){if(!y[h])return;if(y[h]%2)exit(4);sq+=y[h]*y[h]/4;}
  ++ok;int dd[7]={};for(auto [ty,x,v]:e)for(int u:t[ty].a)for(int z:t[ty].b)dd[u-z+3]+=v;
  int ss=0;for(int h:dd)ss+=h*h;
  int num=400*(q*sq-200*200)-ss*q*200;if(num>=0)++pass;if(num>best){best=num;arg=e;}
 }
 void scan(){
  vector<Item> e;for(int v=0;v<q;v+=q/4)e.push_back({i,v,1});
  if(mode==41){
   for(int s=1;s<q/4;++s)for(int z=0;z<q;++z){auto a=e;for(int v=s;v<q;v+=q/4)a.push_back({i,v,1});a.push_back({j,z,2});test(a);}
  }
  for(int x=0;x<q/4;++x)for(int y=0;y<q;++y)for(int z=0;z<q;++z){auto a=e;
   if(mode==41){a.push_back({i,x,2});a.push_back({i,y,2});a.push_back({j,z,2});}
   if(mode==311||mode==32){a.push_back({i,x,2});a.push_back({j,y,2});a.push_back({k,z,2});}
   if(mode==2111){a.push_back({j,x,2});a.push_back({k,y,2});a.push_back({l,z,2});}
   if(mode==221){if(z<y)continue;a.push_back({k,x,2});a.push_back({j,y,2});a.push_back({j,z,2});}
   test(a);
  }
  if(mode==221)for(int x=0;x<q/4;++x)for(int y=0;y<q/4;++y){auto a=e;a.push_back({k,x,2});for(int z=y;z<q;z+=q/4)a.push_back({j,z,1});test(a);}
 }
};
int main(int argc,char**argv){
 if(argc!=2)return 2;int q=atoi(argv[1]);if(q<4||q>256||q%4)return 2;
 vector<Shape> t(20);for(auto&u:t)cin>>u.a[0]>>u.a[1]>>u.b[0]>>u.b[1];int c[4];
 for(int cl=0;cl<12;++cl){for(int& a:c)cin>>a;for(int mode:{41,311,221,2111,32}){
 Scan s;s.q=q;s.mode=mode;s.cl=cl;s.t=t;
 for(int i:c)for(int j:c)if(j!=i)for(int k:c)for(int l:c){
   if((mode==41||mode==32)&&(k!=j||l!=j))continue;
   if(mode==311&&(k<=j||k==i||l!=k))continue;
   if(mode==221&&(k==j||k==i||l!=k))continue;
   if(mode==2111&&(k<=j||l<=k||k==i||l==i))continue;
   s.i=i;s.j=j;s.k=k;s.l=l;s.scan();
 }
 cout<<"{\"q\":"<<q<<",\"clique\":"<<cl<<",\"mode\":"<<mode<<",\"trials\":"<<s.n<<",\"bounded\":"<<s.ok<<",\"passing\":"<<s.pass<<",\"best_num\":"<<s.best<<"}\n";
 }}
}
