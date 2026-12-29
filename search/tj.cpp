// Test: survivors of junc for chain R0,R1,R2 at a target against an exact search of R0->R2.
#include "junc.h"
struct Rec{St s;int cls;};
int main(int c,char**v){bool q=atoi(v[1]);vector<int> R;{stringstream ss(v[2]);string t;while(getline(ss,t,','))R.push_back(stoi(t,0,16));}
 Chain X({R[0],R[2]},q,4);if(!getenv("BYTES"))X.load(0);else{ // plain breadth-first search with one byte per state, for stages with a single corner state
  Lvl&l=*X.L[0];Stage&S=l.S;if(S.Nc!=1)abort();S.prep(4);l.D.init(S.Ne);u8*d=l.D.a;d[S.ident_e]=0;l.cnt.assign(1,1);for(int n=0;l.cnt[n];n++){atomic<u64> ix{0},fd{0};vector<thread> th;for(int t=0;t<4;t++)th.emplace_back([&]{const int K=64;u64 nb[K][64],k=0;auto fl=[&](u64 c){u64 f=0;for(u64 j=0;j<c;j++)for(int m=0;m<S.M;m++){u8*p=&d[nb[j][m]];if(__atomic_load_n(p,__ATOMIC_RELAXED)==255&&__atomic_exchange_n(p,(u8)(n+1),__ATOMIC_RELAXED)==255)f++;}fd+=f;};
      for(;;){u64 b=ix.fetch_add(1<<18);if(b>=S.Ne)break;for(u64 e=b;e<min<u64>(S.Ne,b+(1<<18));e++)if(__atomic_load_n(&d[e],__ATOMIC_RELAXED)==n){S.nbrs(e,nb[k]);for(int m=0;m<S.M;m++)__builtin_prefetch(&d[nb[k][m]]);if(++k==K)fl(k),k=0;}fl(k);k=0;}});for(auto&x:th)x.join();l.cnt.push_back(fd);fprintf(stderr,"%d: %llu\n",n+1,(unsigned long long)fd.load());}
  u64 tot=0;for(u64 x:l.cnt)tot+=x;if(tot!=S.Ne)exit(puts("not all states reached"));l.M=l.cnt.size()-2;}
 const Stage&S=X.L[0]->S;FILE*f=fopen(v[3],"rb");int b;if(fread(&b,4,1,f)!=1)abort();Rec r;map<u64,int> got;
 vector<array<int,12>> sy;for(auto&p:symAll()){bool ok=true;for(int m0:R){int m=0;for(int i=0;i<12;i++)if(m0>>i&1)m|=1<<p[i];ok&=m==m0;}if(ok&&!(getenv("NOSYM")&&sy.size()))sy.push_back(p);}
 while(fread(&r,sizeof r,1,f)==1)for(auto&p:sy){u64 e,cc;St t=sy.size()>1?conj(r.s,p):r.s;/*conj drops edge flips*/if(sy.size()>1&&S.eo)abort();X.idx(t,0,e,cc);got[e*S.Nc+cc]=r.cls;}
 u64 deep=0,miss=0,low=0,exact=0;for(u64 i=0;i<S.Ne*S.Nc;i++){int d=X.L[0]->D.get(i);if(d>b){deep++;auto it=got.find(i);if(it==got.end())miss++;else{if(it->second<d)low++;if(it->second==d)exact++;}}}
 printf("%s target %d: exact max %d, deeper than target %llu, listed %zu, missing %llu, listed too low %llu, class exact %llu\n",v[2],b,X.L[0]->M,(unsigned long long)deep,got.size(),(unsigned long long)miss,(unsigned long long)low,(unsigned long long)exact);return miss||low;}
