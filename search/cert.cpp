// cert quarter R0 R2 target seconds in out.txt slack mids... : finds and writes one full solution for every state in a leftover list, so they can be replayed elsewhere.
// Line: e <30 sticker places or 255> c <20 places> eo <hex> : turns face.power ...
#include "junc.h"
#include <mutex>
struct Rec{St s;int cls;};
int main(int ac,char**av){bool q=atoi(av[1]);int R0=strtol(av[2],0,16),R2=strtol(av[3],0,16),beta=atoi(av[4]);double lim=atof(av[5]);int smax=atoi(av[8]);vector<unique_ptr<Chain>> C;
  FILE*f=fopen(av[6],"rb");int b0;if(!f||fread(&b0,4,1,f)!=1)abort();vector<Rec> A;Rec r;while(fread(&r,sizeof r,1,f)==1)if(r.cls>beta)A.push_back(r);fclose(f);printf("%zu states\n",A.size());fflush(stdout);
  for(int i=9;i<ac;i++){C.emplace_back(new Chain({R0,(int)strtol(av[i],0,16),R2},q,4));C.back()->load(0);C.back()->load(1);}
  vector<string> sol(A.size());vector<atomic<int>> ok(A.size());auto t0=chrono::steady_clock::now();vector<thread> th;atomic<u64> it{0};
  for(int t=0;t<4;t++)th.emplace_back([&,t]{mt19937_64 g(t+7);RND=&g;while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<lim){u64 z=it++;if(z%4096==0){bool all=true;for(auto&o:ok)all&=o;if(all)break;}size_t a=z%A.size();if(ok[a])continue;Rec x=A[a];
     auto&c=C[(z/A.size())%C.size()];int sl=(z/A.size()/C.size())%(smax+1);size_t n=0;c->words(x.s,0,1,sl,beta,[&](const Wd&w){St y=c->apply(x.s,w);if(getenv("DBG")&&it<50)fprintf(stderr,"w %d d0 %d d1 %d\n",w.len,c->depth(x.s,0),c->depth(y,1));if(w.len+c->depth(y,1)>beta)return ++n>30;
        return c->words(y,1,2,0,beta,[&](const Wd&v){// turn both words into a list of turns
          int o=0;if(!ok[a].compare_exchange_strong(o,1))return true;string s;St p=x.s;
          // the first word may be longer than optimal, so rebuild it by a search that ends at exactly the state y
          vector<int> cur;function<bool(St,int,int)> rec=[&](St p2,int left,int last)->bool{if(!left)return !memcmp(p2.e,y.e,30)&&!memcmp(p2.c,y.c,20)&&p2.eo==y.eo;if(c->depth(p2,0)>left)return false;for(auto&m:c->L[0]->S.mv){if(m.first==last&&!q)continue;Wd u=c->idw();c->app(u,m.first,m.second);cur.push_back(m.first*10+m.second);if(rec(c->apply(p2,u),left-1,m.first))return true;cur.pop_back();}return false;};
          if(!rec(x.s,w.len,-1))abort();
          St z2=y;for(;;){int d=c->depth(z2,1);if(!d)break;bool got=false;for(auto&m:c->L[1]->S.mv){Wd u=c->idw();c->app(u,m.first,m.second);St n2=c->apply(z2,u);if(c->depth(n2,1)==d-1){z2=n2;cur.push_back(m.first*10+m.second);got=true;break;}}if(!got)abort();}
          if((int)cur.size()>beta)abort();for(int k:cur)s+=" "+to_string(k/10)+"."+to_string(k%10);sol[a]=s;return true;});});}});
  for(auto&x:th)x.join();f=fopen(av[7],"w");size_t done=0;fprintf(f,"# start faces %03x, end faces %03x, limit %d. State: place of the first sticker of every piece (255 = not looked at), then turns as face.power\n",R0,R2,beta);
  for(size_t i=0;i<A.size();i++){done+=ok[i];fprintf(f,"e");for(int j=0;j<30;j++)fprintf(f," %d",A[i].s.e[j]);fprintf(f," c");for(int j=0;j<20;j++)fprintf(f," %d",A[i].s.c[j]);fprintf(f," eo %x :%s\n",A[i].s.eo,ok[i]?sol[i].c_str():" OPEN");}fclose(f);printf("solved %zu of %zu within %d\n",done,A.size(),beta);}
