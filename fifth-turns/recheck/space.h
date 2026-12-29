// Space of placements of the pieces reachable by faces A but not by faces B (optionally plus flips of B's edges).
#pragma once
#include "geo.h"
static bool FIFTH=false; // count turns of one fifth
static int cost(int m){int p=m%4+1;return FIFTH?min(p,5-p):1;}
// orientation frame for the last two faces c0,c1 : turns of either keep every edge "unflipped"
struct Side{ // edges or corners
  int q;                 // 2 or 3 orientations
  vector<int> slots;     // reachable slots
  vector<int> home;      // tracked pieces (home slots); solved facelet = home*q
  bool flips=false; int frame[30]={0}; // for flips of the untracked pieces
  u64 N; int fac;        // N = perm part * q^k (* 2^(m-1) if flips)
  int spos[30];
  void init(int q_,vector<int> s,vector<int> h){q=q_;slots=s;home=h;memset(spos,-1,sizeof spos);
    for(int i=0;i<(int)s.size();i++)spos[s[i]]=i;
    N=1;for(size_t i=0;i<h.size();i++)N*=(s.size()-i)*q;fac=1;}
  void addFlips(){flips=true;fac=1<<(slots.size()-home.size()-1);N*=fac;}
  // pos: facelets of tracked pieces; fl: flip bit per slot of slots (0/1), for untracked slots only (total even together with tracked)
  u64 rank(const u8*pos,u32 fl)const{u64 r=0;u32 used=0;int n=slots.size(),k=home.size();
    for(int i=0;i<k;i++){int s=spos[pos[i]/q],o=pos[i]%q;r=(r*(n-i)+(s-__builtin_popcount(used&((1u<<s)-1))))*q+o;used|=1u<<s;}
    if(flips){u32 b=0;int c=0;for(int s=0;s<n&&c<n-k-1;s++)if(!(used>>s&1))b|=(fl>>s&1)<<c++;r=r*fac+b;}
    return r;}
  void unrank(u64 r,u8*pos,u32&fl)const{int n=slots.size(),k=home.size();u32 b=0;if(flips){b=r%fac;r/=fac;}
    int d[16],o[16];for(int i=k-1;i>=0;i--){o[i]=r%q;r/=q;d[i]=r%(n-i);r/=(n-i);}
    u32 used=0;int par=0;for(int i=0;i<k;i++){int s=0,c=d[i];for(;;s++)if(!(used>>s&1)){if(!c)break;c--;}used|=1u<<s;pos[i]=slots[s]*q+o[i];par^=(o[i]^frame[slots[s]]^frame[home[i]])&1;}
    fl=0;if(flips){int c=0,last=-1;for(int s=0;s<n;s++)if(!(used>>s&1)){if(c<n-k-1){fl|=(b>>c&1)<<s;par^=b>>c&1;}else last=s;c++;}fl|=(u32)par<<last;}}
  // image under facelet map g
  void act(const u8*g,u8*pos,u32&fl)const{int k=home.size();for(int i=0;i<k;i++)pos[i]=g[pos[i]];
    if(flips){u32 f=0;for(size_t s=0;s<slots.size();s++){int sl=slots[s];int t=g[sl*2];int ch=(t&1)^frame[t/2]^frame[sl];
        f|=((fl>>s&1)^ch)<<spos[t/2];}fl=f;}}
  u64 solved()const{u8 p[16];for(size_t i=0;i<home.size();i++)p[i]=home[i]*q;return rank(p,0);}
  u64 img(const u8*g,u64 r)const{u8 p[16];u32 f;unrank(r,p,f);act(g,p,f);return rank(p,f);}
};
struct Space{ Side E,C; int A,B; vector<int> F; u64 N; vector<vector<u32>> te,tc; vector<int> mf;
  // skE/skC: pieces left untracked on purpose (used only to make small test cases)
  Space(int A_,int B_,int c0=-1,int c1=-1,u32 skE=0,u32 skC=0):A(A_),B(B_){
    vector<int> s,h;for(int i=0;i<30;i++)if(G.eTouch(i,A)){s.push_back(i);if(!G.eTouch(i,B)&&!(skE>>i&1))h.push_back(i);}
    E.init(2,s,h);
    if(c0>=0){for(int i=0;i<30;i++){int a=G.es[i][0],b=G.es[i][1];
        // frame bit = index of the reference sticker: on c0 edges the c0 sticker, on other c1 edges the non-c1 sticker
        if(a==c0||b==c0)E.frame[i]=(b==c0);else if(a==c1||b==c1)E.frame[i]=(a==c1);}
      E.addFlips();}
    s.clear();h.clear();for(int i=0;i<20;i++)if(G.cTouch(i,A)){s.push_back(i);if(!G.cTouch(i,B)&&!(skC>>i&1))h.push_back(i);}
    C.init(3,s,h);N=E.N*C.N;
    for(int f=0;f<12;f++)if(A>>f&1)F.push_back(f);
  }
  void tables(){for(int f:F)for(int p=1;p<5;p++){mf.push_back(f);te.emplace_back(E.N);tc.emplace_back(C.N);auto&a=te.back();auto&b=tc.back();
      #pragma omp parallel for
      for(u64 i=0;i<E.N;i++)a[i]=E.img(G.em[f][p],i);
      for(u64 i=0;i<C.N;i++)b[i]=C.img(G.cm[f][p],i);}}
  u64 solved()const{return E.solved()*C.N+C.solved();}
};
// breadth-first distances, one byte each. Returns max.
static int bfs(Space&S,vector<u8>&D,vector<u64>&cnt){
  D.assign(S.N,255);D[S.solved()]=0;cnt.assign(1,1);u64 tot=1;u64 nc=S.C.N;
  for(int d=0;tot<S.N;d++){u64 add=0;bool back=tot>S.N/2;
    #pragma omp parallel for schedule(dynamic,64) reduction(+:add)
    for(u64 e=0;e<S.E.N;e++){u8*row=&D[e*nc];
      if(!back){ if(!memchr(row,d,nc))continue;
        for(size_t m=0;m<S.te.size();m++)if(cost(m)==1){u8*t=&D[(u64)S.te[m][e]*nc];const u32*c=S.tc[m].data();
          for(u64 j=0;j<nc;j++)if(row[j]==d){u8*q=t+c[j];if(*q==255&&__sync_bool_compare_and_swap(q,255,d+1))add++;}}
      }else{ if(!memchr(row,255,nc))continue;
        for(size_t m=0;m<S.te.size();m++)if(cost(m)==1){const u8*t=&D[(u64)S.te[m][e]*nc];const u32*c=S.tc[m].data();
          for(u64 j=0;j<nc;j++)if(row[j]==255&&t[c[j]]==d){row[j]=d+1;add++;}}
      }}
    if(!add){printf("stuck at %d, reached %llu of %llu\n",d,(unsigned long long)tot,(unsigned long long)S.N);return -1;}
    cnt.push_back(add);tot+=add;}
  return cnt.size()-1;}
