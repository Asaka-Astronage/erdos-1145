// Widths zero and one. Branch on the next occupied coordinate and its membership.
// A pending unmatched point must acquire its mate at the very next coordinate.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
using namespace std;
using Clock = chrono::steady_clock;
struct Solver{
  static constexpr int L=1024;
  int k,d,s,t,seconds;
  int a[L+2]{},b[L+2]{},na=0,nb=0;
  unsigned char counts[2*L+4]{};
  unsigned long long nodes=0;
  bool timeout=false;
  Clock::time_point start=Clock::now();
  bool visit(int x,int gap,bool same){
    if((++nodes&65535)==0 && chrono::duration<double>(Clock::now()-start).count()>seconds){timeout=true;return false;}
    while(gap<=t && counts[gap])++gap;
    if(gap>t && na==nb)return true;
    int last;
    if(na!=nb)last=x;
    else if(!na)last=(gap+d)/2;
    else last=gap-min(a[0],b[0]);
    last=min(last,t+d);
    for(int y=x;y<=last;++y){
      bool okA=na<=nb,okB=nb<=na;
      // Even when A already has a pending rank, A may be inserted together with B.
      bool aFits=true,bFits=true;
      for(int i=0;i<nb;++i)if(counts[y+b[i]]>=k){aFits=false;break;}
      for(int i=0;i<na;++i)if(counts[y+a[i]]>=k){bFits=false;break;}
      if(d && okB && bFits && !same){
        for(int i=0;i<na;++i)++counts[y+a[i]];
        b[nb++]=y;
        if(visit(y+1,gap,false))return true;
        --nb;for(int i=0;i<na;++i)--counts[y+a[i]];
        if(timeout)return false;
      }
      if(!aFits)continue;
      for(int i=0;i<nb;++i)++counts[y+b[i]];
      a[na++]=y;
      if(d && okA && visit(y+1,gap,false))return true;
      if(!timeout && bFits){
        bool both=true;
        for(int i=0;i<na;++i)if(counts[y+a[i]]>=k){both=false;break;}
        if(both){
          for(int i=0;i<na;++i)++counts[y+a[i]];
          b[nb++]=y;
          if(visit(y+1,gap,same))return true;
          --nb;for(int i=0;i<na;++i)--counts[y+a[i]];
        }
      }
      --na;for(int i=0;i<nb;++i)--counts[y+b[i]];
      if(timeout)return false;
    }
    return false;
  }
  void run(){bool sat=visit(0,s,true);
    cout<<"{\"K\":"<<k<<",\"d\":"<<d<<",\"s\":"<<s<<",\"target\":"<<t<<",\"status\":\""<<(sat?"SAT":timeout?"TIMEOUT":"UNSAT")<<"\",\"nodes\":"<<nodes<<",\"seconds\":"<<chrono::duration<double>(Clock::now()-start).count()<<",\"A\":[";
    for(int i=0;i<na;++i)cout<<(i?",":"")<<a[i];cout<<"],\"B\":[";
    for(int i=0;i<nb;++i)cout<<(i?",":"")<<b[i];cout<<"]}\n";
  }
};
int main(int argc,char**argv){if(argc!=6)return 2;Solver v;v.k=atoi(argv[1]);v.d=atoi(argv[2]);v.s=atoi(argv[3]);v.t=atoi(argv[4]);v.seconds=atoi(argv[5]);if(v.k<1||v.k>200||v.d<0||v.d>1||v.s<0||v.t<v.s||v.t+v.d>=Solver::L||v.seconds<1)return 2;v.run();}
