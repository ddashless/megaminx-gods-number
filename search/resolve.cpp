// resolve quarter R0 R2 target slackmax in out mid1 [mid2 ...] : retry the states left by fj/junc through other middle face sets R1' (R2 < R1' < R0).
// Rounds go over the middles with growing slack, so easy states leave early. Best length found is kept as the class.
#include "junc.h"
#include <mutex>
struct Rec{St s;int cls;};
int main(int ac,char**av){bool q=atoi(av[1]);int R0=strtol(av[2],0,16),R2=strtol(av[3],0,16),beta=atoi(av[4]),smax=atoi(av[5]);vector<unique_ptr<Chain>> C;
  FILE*f=fopen(av[6],"rb");int b0;if(!f||fread(&b0,4,1,f)!=1)abort();vector<Rec> A;Rec r;while(fread(&r,sizeof r,1,f)==1)A.push_back(r);fclose(f);if(b0>beta){printf("list starts at %d\n",b0);return 1;}
  {vector<Rec> B;for(auto&x:A)if(x.cls>beta)B.push_back(x);A.swap(B);}
  for(int i=8;i<ac;i++){int m=strtol(av[i],0,16);assert((m&R0)==m&&(R2&m)==R2);C.emplace_back(new Chain({R0,m,R2},q,4));C.back()->load(0);C.back()->load(1);}
  printf("%zu states over %d\n",A.size(),beta);fflush(stdout);
  // rounds: slack, ways tried per state. State after every round is saved, so a restart continues from the shorter list.
  auto save=[&](const char*p){string t=string(p)+".tmp";FILE*g=fopen(t.c_str(),"wb");int b=beta;fwrite(&b,4,1,g);if(A.size())fwrite(A.data(),sizeof(Rec),A.size(),g);fclose(g);rename(t.c_str(),p);};
  // bursts of at most 30 ways with random turn order; the number of bursts grows per round
  int per=C.size()*(smax+1);for(int round=0,bursts=1;round<14&&A.size();round++,bursts*=round<3?1:3){atomic<size_t> ix{0};vector<thread> th;auto t0=chrono::steady_clock::now();size_t ch=A.size()>100000?64:1;
    for(int t=0;t<4;t++)th.emplace_back([&,t]{mt19937_64 g(round*100+t);RND=&g;for(;;){size_t i=ix.fetch_add(ch);if(i>=A.size())break;for(size_t j=i;j<min(A.size(),i+ch);j++){Rec&x=A[j];
        for(int u=0;u<bursts*per&&x.cls>beta;u++){auto&c=C[u%C.size()];int sl=u/C.size()%(smax+1);size_t n=0;c->words(x.s,0,1,sl,x.cls-1,[&](const Wd&w){int d=w.len+c->depth(c->apply(x.s,w),1);if(d<x.cls)x.cls=d;return x.cls<=beta||++n>30;});}}}});
    for(auto&x:th)x.join();vector<Rec> B;map<int,u64> h;for(auto&x:A)if(x.cls>beta)B.push_back(x),h[x.cls]++;A.swap(B);printf("bursts %d: %zu left",bursts*per,A.size());for(auto&[d,n]:h)printf(" %d:%llu",d,(unsigned long long)n);printf("  %.0fs\n",chrono::duration<double>(chrono::steady_clock::now()-t0).count());fflush(stdout);save(av[6]);}
  save(av[7]);printf("RESULT %03x->%03x within %d: %s, %zu left\n",R0,R2,beta,A.empty()?"all":"NOT all",A.size());}
