// Chains of stages, and removal of worst cases over a junction (prefix of the chain, next stage).
#pragma once
#include "stage.h"
#include <sys/mman.h>
#include <fcntl.h>
#include <unistd.h>
struct Dep{bool nib=false;int sh=0;unordered_map<u64,u8> small;vector<u8> v;u8*a=nullptr;size_t sz=0; // up to 3e9 states: bytes in memory; above: 4 bits per state in a memory-mapped file
  void init(u64 n,const string&f=""){nib=n>3000000000ull;sz=nib?(n+1)/2:n;if(!nib){v.assign(n,0xff);a=v.data();}else{int fd=open(f.c_str(),O_RDWR|O_CREAT,0644);if(fd<0||ftruncate(fd,4096+sz))abort();u8*m=(u8*)mmap(0,4096+sz,PROT_READ|PROT_WRITE,MAP_SHARED,fd,0);if(m==MAP_FAILED)abort();a=m+4096;close(fd);}}
  inline int get(u64 i)const{if(!nib)return a[i];int c=a[i>>1]>>((i&1)*4)&15;if(!sh||!c)return c;if(c>1)return c+sh;auto it=small.find(i);return it==small.end()?sh+1:it->second;}
  inline void set(u64 i,int d){if(nib)__atomic_or_fetch(&a[i>>1],(u8)(d<<((i&1)*4)),__ATOMIC_RELAXED);else a[i]=d;}
  inline void pre(u64 i)const{__builtin_prefetch(&a[nib?i>>1:i]);}};
struct Lvl{Stage S;Dep D;vector<u64> cnt;int M;Lvl(int R,int R2,bool q):S(R,R2,q){}};
struct St{u8 e[30],c[20];u32 eo;}; // e[x]: location of sticker 0 of edge x; eo: orientation bit per position (reference of the orientation stage)
struct Wd{u8 ep[60],cp[60];int len;};
static thread_local mt19937_64*RND=nullptr; // if set, turns are tried in a random rotation at every node
struct Chain{
  vector<int> R;bool q;int T;vector<unique_ptr<Lvl>> L;int eoL=-1;int gref[30]={0};
  Chain(vector<int> r,bool q_,int T_):R(r),q(q_),T(T_){for(size_t i=0;i+1<R.size();i++){L.emplace_back(new Lvl(R[i],R[i+1],q));if(L[i]->S.eo){assert(eoL<0);eoL=i;copy(L[i]->S.ref,L[i]->S.ref+30,gref);}
      if(L[i]->S.eoR)copy(L[i]->S.ref,L[i]->S.ref+30,L[i]->S.ref);}}
  string nm(int i){char b[64];sprintf(b,"tab/%03x_%03x_%d.dep",R[i],R[i+1],q);return b;}
  bool fill(Lvl&l,const string&nm){Stage&S=l.S;return bfs(S,T,l.cnt,[&](int d,const vector<u64>&F,u64 W){if(l.D.nib){if(d-l.D.sh>15)abort();if(d<=l.D.sh)for(u64 i=0;i<F.size();i++)for(u64 x=F[i];x;x&=x-1)l.D.small[(i/W)*S.Nc+(i%W)*64+__builtin_ctzll(x)]=d;if(!d)return;}vector<thread> th;const u64 B=max<u64>(1,S.Ne/2000);atomic<u64> ix{0};
      for(int t=0;t<T;t++)th.emplace_back([&]{for(;;){u64 e0=ix.fetch_add(B);if(e0>=S.Ne)break;for(u64 e=e0;e<min(S.Ne,e0+B);e++)for(u64 w=0;w<W;w++)for(u64 x=F[e*W+w];x;x&=x-1)l.D.set(e*S.Nc+w*64+__builtin_ctzll(x),d);}});for(auto&x:th)x.join();},l.D.nib);}
  void load(int i){Lvl&l=*L[i];Stage&S=l.S;u64 N=S.Ne*S.Nc;string f=nm(i);bool have=access(f.c_str(),R_OK)==0;
    l.D.sh=q&&N>3000000000ull?5:0;if(N>3000000000ull){ // 4-bit file: header page = level count and counts, then nibbles (0 only for the solved state)
      string g=have?f:f+".tmp";if(!have)unlink(g.c_str());l.D.init(N,g);u64*h=(u64*)(l.D.a-4096);if(have){l.cnt.assign(h+1,h+1+h[0]);S.prep(T);
        if(l.D.sh){vector<u64> cur{S.ident_e*S.Nc+S.ident_c};l.D.small[cur[0]]=0;u64 nb[64];for(int d=1;d<=l.D.sh;d++){vector<u64> nx;for(u64 i:cur){S.nbrs(i/S.Nc,nb);for(int m=0;m<S.M;m++){u64 j=nb[m]*S.Nc+S.ctab[m][i%S.Nc];if(l.D.small.emplace(j,d).second)nx.push_back(j);}}cur.swap(nx);}}}
      else{bool ok=fill(l,f);assert(ok);h[0]=l.cnt.size();copy(l.cnt.begin(),l.cnt.end(),h+1);msync(h,4096+l.D.sz,MS_SYNC);rename(g.c_str(),f.c_str());}}
    else{l.D.init(N);FILE*fp=have?fopen(f.c_str(),"rb"):nullptr;
    if(fp){u64 k;if(fread(&k,8,1,fp)!=1)abort();l.cnt.resize(k);if(fread(l.cnt.data(),8,k,fp)!=k||fread(l.D.a,1,l.D.sz,fp)!=l.D.sz)abort();fclose(fp);S.prep(T);}
    else{bool ok=fill(l,f);assert(ok);
      fp=fopen((f+".tmp").c_str(),"wb");u64 k=l.cnt.size();fwrite(&k,8,1,fp);fwrite(l.cnt.data(),8,k,fp);fwrite(l.D.a,1,l.D.sz,fp);fclose(fp);rename((f+".tmp").c_str(),f.c_str());}}
    l.M=l.cnt.size()-1;fprintf(stderr,"stage %d %03x->%03x max %d tail",i,R[i],R[i+1],l.M);for(int d=max(0,l.M-4);d<=l.M;d++)fprintf(stderr," %llu",(unsigned long long)l.cnt[d]);fprintf(stderr,"\n");}
  Wd idw()const{Wd w;for(int i=0;i<60;i++)w.ep[i]=w.cp[i]=i;w.len=0;return w;}
  void app(Wd&w,int f,int p)const{for(int i=0;i<60;i++){w.ep[i]=G.ep[f][p][w.ep[i]];w.cp[i]=G.cp[f][p][w.cp[i]];}w.len++;}
  static Wd inv(const Wd&w){Wd r;for(int i=0;i<60;i++){r.ep[w.ep[i]]=i;r.cp[w.cp[i]]=i;}r.len=w.len;return r;}
  static Wd mul(const Wd&a,const Wd&b){Wd r;for(int i=0;i<60;i++){r.ep[i]=b.ep[a.ep[i]];r.cp[i]=b.cp[a.cp[i]];}r.len=a.len+b.len;return r;} // a then b
  u32 aeo(u32 x,const Wd&w)const{u32 r=0;for(int p=0;p<30;p++){int s=w.ep[2*p+gref[p]];int b=(x>>p&1)^((s&1)!=gref[s/2]);r|=(u32)b<<(s/2);}return r;}
  St apply(const St&s,const Wd&w)const{St r;for(int i=0;i<30;i++)r.e[i]=s.e[i]==255?255:w.ep[s.e[i]];for(int i=0;i<20;i++)r.c[i]=s.c[i]==255?255:w.cp[s.c[i]];r.eo=eoL>=0?aeo(s.eo,w):0;return r;}
  St solved(int upto)const{St s;memset(&s,255,sizeof s);s.eo=0;for(int l=0;l<upto;l++){for(int x:L[l]->S.eT)s.e[x]=2*x;for(int x:L[l]->S.cT)s.c[x]=3*x;}return s;}
  // index of stage l's part of a state whose earlier stages are solved
  void idx(const St&s,int l,u64&e,u64&c)const{const Stage&S=L[l]->S;int p[30],o[30];for(int i=0;i<S.kE;i++){int x=S.eT[i],t=s.e[x];p[i]=S.eI[t/2];o[i]=S.oD==2?(t&1)^S.ref[x]^S.ref[t/2]:0;}e=S.rankT(p,o,S.kE,S.nE,S.oD);
    if(S.eo){u32 b=0;for(int i=0;i<S.nE;i++)b|=(s.eo>>S.ePos[i]&1)<<i;e=e<<S.eoBits|(b&((1u<<S.eoBits)-1));}
    for(int i=0;i<S.kC;i++){int t=s.c[S.cT[i]];p[i]=S.cI[t/3];o[i]=t%3;}c=S.rankT(p,o,S.kC,S.nC,3);}
  // place stage l's pieces as given by its index; other pieces untouched
  void put(St&s,int l,u64 e,u64 c)const{const Stage&S=L[l]->S;int p[30],o[30];u32 b=0;if(S.eo){b=e&((1u<<S.eoBits)-1);e>>=S.eoBits;if(__builtin_popcount(b)&1)b|=1u<<(S.nE-1);s.eo=0;for(int i=0;i<S.nE;i++)s.eo|=(b>>i&1)<<S.ePos[i];}
    S.unrankT(e,p,o,S.kE,S.nE,S.oD);for(int i=0;i<S.kE;i++){int x=S.eT[i],q=S.ePos[p[i]];int oo=S.oD==2?o[i]:(S.eo?(b>>p[i]&1):0);s.e[x]=2*q+(oo^S.ref[x]^S.ref[q]);}
    S.unrankT(c,p,o,S.kC,S.nC,3);for(int i=0;i<S.kC;i++)s.c[S.cT[i]]=3*S.cPos[p[i]]+o[i];}
  int depth(const St&s,int l)const{u64 e,c;idx(s,l,e,c);return L[l]->D.get(e*L[l]->S.Nc+c);}
  // ways to solve stages a..b-1 one after the other; every stage may use its own optimum plus a share of the common slack; total length <= maxlen
  typedef function<bool(const Wd&)> CB; // returns true to stop
  bool words(const St&s,int a,int b,int slack,int maxlen,const CB&cb)const{return start(s,a,b,slack,maxlen,idw(),cb);}
  bool start(const St&s0,int a,int b,int slack,int maxlen,const Wd&w,const CB&cb)const{
    if(a==b)return cb(w);St t=apply(s0,w);u64 e,c;idx(t,a,e,c);int d=L[a]->D.get(e*L[a]->S.Nc+c);if(w.len+d>maxlen)return false;return dfs(s0,a,b,e,c,d+slack,maxlen,w,-1,cb);}
  bool dfs(const St&s0,int a,int b,u64 e,u64 c,int lim,int maxlen,const Wd&w,int last,const CB&cb,int lastp=0)const{
    const Lvl&l=*L[a];int d=l.D.get(e*l.S.Nc+c);if(d>lim||w.len+d>maxlen)return false;
    if(d==0&&(last<0||!(R[a+1]>>last&1))&&start(s0,a+1,b,lim,maxlen,w,cb))return true;
    if(!lim)return false;
    u64 nb[64];l.S.nbrs(e,nb);
    int ro=RND?(*RND)()%l.S.M:0;for(int m0=0;m0<l.S.M;m0++){int m=(m0+ro)%l.S.M;int f=l.S.mv[m].first;int p=l.S.mv[m].second,np=p;if(f==last){if(!q||p!=lastp)continue;np=9;/* quarter metric: same turn at most twice in a row */}else if(last>f&&!G.adj[f][last])continue;u64 c2=l.S.ctab[m][c];if(l.D.get(nb[m]*l.S.Nc+c2)>lim-1)continue;Wd x=w;app(x,f,l.S.mv[m].second);if(dfs(s0,a,b,nb[m],c2,lim-1,maxlen,x,f,cb,np))return true;}
    return false;}
};
static vector<array<int,12>> symAll(){vector<array<int,12>> sym;auto opp=[&](int f){for(int g=0;g<12;g++)if(g!=f&&!G.adj[f][g]){bool ok=true;for(int h=0;h<12;h++)if(G.adj[f][h]&&G.adj[g][h])ok=false;if(ok)return g;}abort();};
  for(int a=0;a<12;a++)for(int k=0;k<5;k++)for(int d=1;d<5;d+=3){array<int,12> p;p.fill(-1);p[0]=a;for(int i=0;i<5;i++)p[G.nb[0][i]]=G.nb[a][(k+i*d)%5];for(int f=0;f<12;f++)if(p[f]<0)p[f]=opp(p[opp(f)]);sym.push_back(p);}return sym;}
// rename pieces and places by the face map p (reflections allowed: corner stickers are carried by face, and the piece twist is read off sticker 0)
static St conj(const St&s,const array<int,12>&p){St r;memset(&r,255,sizeof r);r.eo=0;
  auto me=[&](int t){int a=p[G.E[t/2][t&1]],b=p[G.E[t/2][!(t&1)]];return G.es(G.eid[a][b],a);};
  auto mc=[&](int t){const int*z=G.C[t/3];return G.cs(G.cid[p[z[0]]][p[z[1]]][p[z[2]]],p[z[t%3]]);};
  for(int x=0;x<30;x++)if(s.e[x]!=255){int h=me(2*x);r.e[h/2]=me(s.e[x])^(h&1);}
  for(int x=0;x<20;x++)if(s.c[x]!=255){for(int k=0;k<3;k++){int h=mc(3*x+k);if(h%3==0)r.c[h/3]=mc(s.c[x]/3*3+(s.c[x]+k)%3);}}
  return r;}
