// Count each output by multiplying the two aggregate coordinate distributions.
// All origin weights are doubled, so (weightA * weightB)/2 is the output.
#include <algorithm>
#include <array>
#include <iostream>
#include <utility>
#include <vector>
using namespace std;
struct Shape {int a[2],b[2];};
int main(){
 vector<Shape> ty(20);for(auto &u:ty)cin>>u.a[0]>>u.a[1]>>u.b[0]>>u.b[1];
 for(int cnum=0;cnum<12;++cnum){int c[4];for(int&i:c)cin>>i;
 for(int mode:{21,22,31,211}){int count=0,good=0,trials=0;double slack=-100;
 for(int i:c)for(int j:c)if(j!=i)for(int k:c){
    if(mode==211?(k==i||k<=j):(k!=j))continue;
    int dif[7]={},size=mode==21?3:4;
    for(int h:c){int n=h==i?(mode==31?3:2):h==j?(mode==22?2:1):h==k?1:0;
      for(int a:ty[h].a)for(int b:ty[h].b)dif[a-b+3]+=n;}
    int sq=0;for(int a:dif)sq+=a*a;
    for(int q=mode==21?20:32;q<=(mode==21?72:128);q+=4){
      for(int x=0;x<q/4;++x)for(int z=mode==22?1:0;z<(mode==22?q/2+1:mode==21?1:q);++z){
         ++trials;vector<pair<int,int>> aa,bb;
         auto put=[&](int h,int s,int h2){
          for(int a:ty[h].a)aa.emplace_back((s+a+q)%q,h2);
          for(int b:ty[h].b)bb.emplace_back((s+b+q)%q,h2);
         };
         for(int s=0;s<q;s+=q/4)put(i,s,1);
         if(mode==21)put(j,x,2);
         if(mode==22){put(j,x,2);put(j,x+z,2);}
         if(mode==31){put(i,x,2);put(j,z,2);}
         if(mode==211){put(j,x,2);put(k,z,2);}
         int r[128]={};bool ok=true;
         for(auto [a,v]:aa){for(auto [b,w]:bb){int s=a+b;if(s>=q)s-=q;if((r[s]+=v*w)>8){ok=false;break;}}if(!ok)break;}
         if(!ok||*min_element(r,r+q)<2)continue;
         int squares=0,total=0;for(int n=0;n<q;++n){if(r[n]%2)return 3;int y=r[n]/2;squares+=y*y;total+=y;}
         if(total!=8*size*size)return 4;
         ++count;long long numer=4LL*size*size*(1LL*q*squares-total*total)-1LL*sq*q*total;
         long long denom=4LL*size*size*q*total;if(numer>=0)++good;
         slack=max(slack,double(numer)/denom);
      }
    }
 }
 cout<<cnum<<" "<<mode<<" "<<trials<<" "<<count<<" "<<good<<" "<<slack<<"\n";
 }}
}
