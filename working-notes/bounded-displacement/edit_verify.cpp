// Independent check: generate a CNF of obligatory old-rank deletions per
// proposed new rank. For each exact deletion set, first test an optimistic
// cover, then branch on including/excluding individual optional ranks.
#include <algorithm>
#ifdef USE_CADICAL
#include <cadical.hpp>
#endif
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Bits=__uint128_t;
using Pt=pair<int,int>;
using Clock=chrono::steady_clock;
Bits bitv(int i){return Bits(1)<<i;}
int wt(Bits x){return __builtin_popcountll(uint64_t(x))+__builtin_popcountll(uint64_t(x>>64));}
struct Verify{
 int k,d,t,h,sec,serial=0;vector<Pt> old,extra,answer;map<Bits,vector<int>> lib;vector<int> mark,A,B,ids,holes;
 vector<vector<int>> singles;vector<vector<Bits>> basis;vector<Bits> clauses;set<Bits> seen;
 unsigned long long leaves=0,pass=0,steps=0;bool timeup=false;Clock::time_point begin=Clock::now();
 bool expired(){return chrono::duration<double>(Clock::now()-begin).count()>=sec;}
 void tuples(const vector<Bits>& reps,int start,int need,Bits support,set<Bits>& out){
   if(!need){out.insert(support);return;}
   for(int i=start;i<=int(reps.size())-need;++i)tuples(reps,i+1,need-1,support|reps[i],out);
 }
 void transversals(Bits choice,int spare,set<Bits>& out){
   if(!seen.insert(choice).second)return;
   for(auto c:clauses)if(!(choice&c)){
      if(!spare)return;
      for(;c;c&=c-1)transversals(choice|(c&-c),spare-1,out);
      return;
   }
   // Keeping nonminimal satisfying masks as well is harmless.
   out.insert(choice);
 }
 void make_index(){
   int m=old.size();basis.resize(2*(t+d)+1);singles.resize(m);A.assign(t+d+1,0);B=A;
   for(int i=0;i<m;++i){A[old[i].first]=B[old[i].second]=1;
      for(int j=0;j<m;++j)basis[old[i].first+old[j].second].push_back(bitv(i)|bitv(j));}
   for(int n=0;n<=t;++n)if(basis[n].size()==1)for(int i=0;i<m;++i)if(basis[n][0]&bitv(i))singles[i].push_back(n);
   for(int y=0;y<=t+d;++y)for(int x=max(0,y-d);x<=min(t+d,y+d);++x){
      Pt p(x,y);if(find(old.begin(),old.end(),p)!=old.end())continue;
      Bits compulsory=0;map<int,vector<Bits>> rows;rows[x+y].push_back(0);
      for(int i=0;i<m;++i){
         auto [a,b]=old[i];
         if((x-a)*(y-b)<=0){compulsory|=bitv(i);continue;}
         rows[x+b].push_back(bitv(i));rows[a+y].push_back(bitv(i));
      }
      if(wt(compulsory)>h)continue;
      set<Bits> all;for(auto &[n,rs]:rows){
         for(Bits s:basis[n])if(!(s&compulsory))rs.push_back(s);
         tuples(rs,0,k+1,0,all);
      }
      clauses.assign(all.begin(),all.end());sort(clauses.begin(),clauses.end(),[](Bits a,Bits b){return wt(a)<wt(b)||(wt(a)==wt(b)&&a<b);});
      seen.clear();set<Bits> out;transversals(compulsory,h-wt(compulsory),out);
      if(out.empty())continue;
      int id=extra.size();extra.push_back(p);for(auto s:out)lib[s].push_back(id);
   }
   mark.assign(extra.size(),0);
 }
 bool coverable(int n,const vector<int>& opts)const{
    for(int i:opts){auto [x,y]=extra[i];if((x<=n&&B[n-x])||(y<=n&&A[n-y]))return true;}
    for(int i:opts)for(int j:opts)if(extra[i].first+extra[j].second==n)return true;
    return false;
 }
 bool branch(const vector<Pt>& keep,const vector<int>& opts){
    ++steps;vector<unsigned char> row(2*(t+d)+1);
    for(auto p:keep)for(auto q:keep)if(++row[p.first+q.second]>k)return false;
    bool full=true;for(int n=0;n<=t;++n)if(!row[n]){
       full=false;if(!coverable(n,opts))return false;
    }
    if(full){answer=keep;return true;}
    int id=opts.back();Pt z=extra[id];vector<int> remain(opts.begin(),opts.end()-1);
    if(branch(keep,remain))return true;
    for(auto p:keep)if((p.first-z.first)*(p.second-z.second)<=0)return false;
    vector<Pt> more=keep;more.push_back(z);vector<int> valid;
    for(int a:remain){Pt q=extra[a];if((q.first-z.first)*(q.second-z.second)>0)valid.push_back(a);}
    A[z.first]=B[z.second]=1;bool result=branch(more,valid);A[z.first]=B[z.second]=0;return result;
 }
#ifdef USE_CADICAL
 bool check_sat(const vector<Pt>& keep,const vector<int>& opts){
   ++steps;int size=2*(t+d)+1;vector<int> baseline(size);vector<vector<int>> terms(size);
   for(auto p:keep)for(auto q:keep)++baseline[p.first+q.second];
   for(int n=0;n<=t;++n)if(!baseline[n]&&!coverable(n,opts))return false;
   CaDiCaL::Solver sat;sat.set("quiet",1);int fresh=opts.size();
   auto add=[&](initializer_list<int> c){for(int l:c)sat.add(l);sat.add(0);};
   for(int i=0;i<int(opts.size());++i){
      int u=i+1;auto p=extra[opts[i]];terms[p.first+p.second].push_back(u);
      for(auto q:keep){terms[p.first+q.second].push_back(u);terms[q.first+p.second].push_back(u);}
      for(int j=0;j<i;++j){
         int v=j+1;auto q=extra[opts[j]];
         if((p.first-q.first)*(p.second-q.second)<=0){add({-u,-v});continue;}
         int z=++fresh;add({-z,u});add({-z,v});add({z,-u,-v});
         terms[p.first+q.second].push_back(z);terms[q.first+p.second].push_back(z);
      }
   }
   for(int n=0;n<size;++n){
      if(n<=t&&!baseline[n]){for(int v:terms[n])sat.add(v);sat.add(0);}
      int limit=k-baseline[n];if(limit<0)return false;
      if(int(terms[n].size())<=limit)continue;
      if(!limit){for(int v:terms[n])add({-v});continue;}
      vector<int> prev;
      for(int v:terms[n]){
         if(int(prev.size())==limit)add({-v,-prev.back()});
         vector<int> row(min(limit,int(prev.size())+1));for(int &z:row)z=++fresh;
         add({-v,row[0]});for(int j=0;j<int(prev.size());++j){
            add({-prev[j],row[j]});if(j+1<int(row.size()))add({-prev[j],-v,row[j+1]});
         }prev=std::move(row);
      }
   }
   int res=sat.solve();if(res==20)return false;if(res!=10)exit(3);
   answer=keep;for(int i=0;i<int(opts.size());++i)if(sat.val(i+1)>0)answer.push_back(extra[opts[i]]);
   return true;
 }
#endif
 bool check(Bits drop){
   ++leaves;if((leaves&8191)==0&&expired()){timeup=true;return false;}
   ++serial;vector<int> opts;
   for(Bits mask=drop;;mask=(mask-1)&drop){
       auto it=lib.find(mask);if(it!=lib.end())for(int id:it->second)if(mark[id]!=serial){mark[id]=serial;opts.push_back(id);}
       if(!mask)break;
   }
   if(!coverable(t,opts))return false;
   for(int i:ids)for(int n:singles[i])if(!coverable(n,opts))return false;
   ++pass;vector<Pt> keep;for(int i=0;i<int(old.size());++i)if(!(drop&bitv(i)))keep.push_back(old[i]);
#ifdef USE_CADICAL
   return check_sat(keep,opts);
#else
   return branch(keep,opts);
#endif
 }
 bool iterate(int i,int remaining,Bits mask){
   if(!remaining)return check(mask);
   for(int j=i;j<=int(old.size())-remaining;++j){
      ids.push_back(j);auto [a,b]=old[j];A[a]=B[b]=0;
      bool ok=iterate(j+1,remaining-1,mask|bitv(j));
      A[a]=B[b]=1;ids.pop_back();if(ok||timeup)return ok;
   }
   return false;
 }
 void run(){
   int a,b;while(cin>>a>>b)old.emplace_back(a,b);make_index();bool ok=iterate(0,h,0);
   sort(answer.begin(),answer.end());
   cout<<"{\"K\":"<<k<<",\"d\":"<<d<<",\"T\":"<<t<<",\"h\":"<<h<<",\"domain\":"<<old.size()+extra.size()<<",\"deletions\":"<<leaves<<",\"optimistic_pass\":"<<pass<<",\"nodes\":"<<steps<<",\"seconds\":"<<chrono::duration<double>(Clock::now()-begin).count()<<",\"status\":\""<<(ok?"SAT":timeup?"TIMEOUT":"UNSAT")<<"\",\"A\":[";
   for(size_t i=0;i<answer.size();++i)cout<<(i?",":"")<<answer[i].first;
   cout<<"],\"B\":[";for(size_t i=0;i<answer.size();++i)cout<<(i?",":"")<<answer[i].second;cout<<"]}\n";
 }
};
int main(int argc,char**argv){if(argc!=6)return 2;Verify v;v.k=atoi(argv[1]);v.d=atoi(argv[2]);v.t=atoi(argv[3]);v.h=atoi(argv[4]);v.sec=atoi(argv[5]);v.run();}
