// rres quarter R0 R2 target seconds in out slack mids... : random restarts for the last few states; prints a solution length found for each
#include "junc.h"
#include <mutex>
struct Rec{St s;int cls;};
int main(int ac,char**av){bool q=atoi(av[1]);int R0=strtol(av[2],0,16),R2=strtol(av[3],0,16),beta=atoi(av[4]);double lim=atof(av[5]);int smax=atoi(av[8]);vector<unique_ptr<Chain>> C;
  FILE*f=fopen(av[6],"rb");int b0;if(!f||fread(&b0,4,1,f)!=1)abort();vector<Rec> A;Rec r;while(fread(&r,sizeof r,1,f)==1)if(r.cls>beta)A.push_back(r);fclose(f);
  for(int i=9;i<ac;i++){C.emplace_back(new Chain({R0,(int)strtol(av[i],0,16),R2},q,4));C.back()->load(0);C.back()->load(1);}
  for(auto&x:A){printf("cls %d eo %x e",x.cls,x.s.eo);for(int i=0;i<30;i++)if(x.s.e[i]!=255)printf(" %d:%d",i,x.s.e[i]);printf(" c");for(int i=0;i<20;i++)if(x.s.c[i]!=255)printf(" %d:%d",i,x.s.c[i]);for(auto&c:C)printf(" [%d]",c->depth(x.s,0));puts("");}
  vector<u64> tried(A.size(),0);auto t0=chrono::steady_clock::now();vector<thread> th;atomic<u64> it{0};
  for(int t=0;t<4;t++)th.emplace_back([&,t]{mt19937_64 g(t+7);RND=&g;while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<lim){u64 z=it++;Rec&x=A[z%A.size()];if(x.cls<=beta){bool all=true;for(auto&y:A)all&=y.cls<=beta;if(all)break;continue;}
     auto&c=C[(z/A.size())%C.size()];int sl=(z/A.size()/C.size())%(smax+1);size_t n=0;c->words(x.s,0,1,sl,x.cls-1,[&](const Wd&w){int d=w.len+c->depth(c->apply(x.s,w),1);if(d<x.cls)x.cls=d;return x.cls<=beta||++n>30;});__atomic_fetch_add(&tried[z%A.size()],n,__ATOMIC_RELAXED);}});
  for(auto&x:th)x.join();vector<Rec> B;for(size_t i=0;i<A.size();i++)if(A[i].cls>beta){B.push_back(A[i]);printf("open: state %zu, ways tried %llu\n",i,(unsigned long long)tried[i]);}
  f=fopen(av[7],"wb");fwrite(&beta,4,1,f);if(B.size())fwrite(B.data(),sizeof(Rec),B.size(),f);fclose(f);printf("RANDOM %03x->%03x within %d: %zu of %zu left\n",R0,R2,beta,B.size(),A.size());}
