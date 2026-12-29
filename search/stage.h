// Megaminx stage search. Faces 0..11. A stage goes from "only faces R turn" to "only faces R2 turn" (R2 subset of R).
// Solved by the stage: every piece touched by R but not by R2, plus edge orientation if R2 is 2-colourable and R is not.
// State = (row = edge part, column = corner part). Pieces are tracked by the location of one sticker.
#pragma once
#include <bits/stdc++.h>
#include <thread>
#include <atomic>
using namespace std;
typedef uint32_t u32; typedef uint64_t u64; typedef uint8_t u8;
struct Geo{
  int nb[12][5]; bool adj[12][12]; // cyclic neighbours
  int E[30][2],C[20][3]; int eid[12][12],cid[12][12][12];
  int phi[12][12];
  int es(int e,int f)const{return 2*e+(E[e][1]==f);}
  int cs(int c,int f)const{for(int k=0;k<3;k++)if(C[c][k]==f)return 3*c+k;abort();}
  int ep[12][5][60],cp[12][5][60]; // sticker perms, power 0..4
  Geo(){
    // icosahedron vertices = faces: 0 top, 1..5 upper ring, 6..10 lower ring, 11 bottom. upper i touches lower i,i+1
    auto U=[](int i){return 1+(i%5+5)%5;};auto L=[](int i){return 6+(i%5+5)%5;};
    for(int i=0;i<5;i++){nb[0][i]=U(i);nb[11][4-i]=L(i);
      int a[5]={0,U(i-1),L(i),L(i+1),U(i+1)};copy(a,a+5,nb[U(i)]);
      int b[5]={11,L(i+1),U(i),U(i-1),L(i-1)};copy(b,b+5,nb[L(i)]);}
    memset(adj,0,sizeof adj);for(int f=0;f<12;f++)for(int k=0;k<5;k++)adj[f][nb[f][k]]=1;
    int n=0;for(int a=0;a<12;a++)for(int b=a+1;b<12;b++){assert(adj[a][b]==adj[b][a]);if(adj[a][b]){E[n][0]=a;E[n][1]=b;eid[a][b]=eid[b][a]=n++;}}assert(n==30);
    n=0;for(int a=0;a<12;a++)for(int k=0;k<5;k++){int b=nb[a][k],c=nb[a][(k+1)%5];assert(adj[b][c]);if(a<b&&a<c){C[n][0]=a;C[n][1]=b;C[n][2]=c;int p[3]={a,b,c};sort(p,p+3);do cid[p[0]][p[1]][p[2]]=n;while(next_permutation(p,p+3));n++;}}assert(n==20);
    for(int f=0;f<12;f++){int q[12];iota(q,q+12,0);for(int k=0;k<5;k++)q[nb[f][k]]=nb[f][(k+1)%5];
      for(int s=0;s<60;s++){ep[f][0][s]=cp[f][0][s]=s;
        int e=s/2,x=E[e][s%2];int a=E[e][0],b=E[e][1];ep[f][1][s]=(a==f||b==f)?es(eid[q[a]][q[b]],q[x]):s;
        int c=s/3;x=C[c][s%3];int*z=C[c];cp[f][1][s]=(z[0]==f||z[1]==f||z[2]==f)?cs(cid[q[z[0]]][q[z[1]]][q[z[2]]],q[x]):s;}
      for(int p=2;p<5;p++)for(int s=0;s<60;s++){ep[f][p][s]=ep[f][1][ep[f][p-1][s]];cp[f][p][s]=cp[f][1][cp[f][p-1][s]];}
      for(int s=0;s<60;s++){assert(ep[f][1][ep[f][4][s]]==s);assert(cp[f][1][s/3*3]/3==cp[f][1][s]/3);assert((cp[f][1][s]-cp[f][1][s/3*3]+3)%3==s%3);}}
  }
  // 2-colouring of the faces in mask; false if there is an odd cycle
  bool bip(int m,int*col)const{fill(col,col+12,-1);for(int s=0;s<12;s++)if(m>>s&1&&col[s]<0){col[s]=0;vector<int>q{s};while(q.size()){int a=q.back();q.pop_back();for(int k=0;k<5;k++){int b=nb[a][k];if(!(m>>b&1))continue;if(col[b]<0){col[b]=!col[a];q.push_back(b);}else if(col[b]==col[a])return false;}}}return true;}
  bool conn(int m)const{if(!m)return false;int r=m&-m,o=0;while(r!=o){o=r;for(int a=0;a<12;a++)if(r>>a&1)for(int k=0;k<5;k++)if(m>>nb[a][k]&1)r|=1<<nb[a][k];}return r==m;}
};
static const Geo G;
struct Stage{
  int R,R2; bool eoR,eo; // eoR: edge orientation already preserved by R. eo: orientation of all edges fixed by this stage
  vector<int> ePos,cPos,eT,cT; int eI[30],cI[20]; // positions in play, tracked pieces
  int ref[30]; // reference sticker (0/1) of each edge position
  vector<pair<int,int>> mv; int M;
  int nE,nC,kE,kC,oD; u64 pE,Ne,Nc; int eoBits;
  vector<array<u8,30>> ppos; vector<u32> flip; vector<vector<u32>> ctab; vector<u32> etab;
  u64 ident_e,ident_c;
  Stage(int R_,int R2_,bool quarter):R(R_),R2(R2_){
    int c1[12],c2[12];eoR=G.bip(R,c1);bool b2=G.bip(R2,c2);eo=b2&&!eoR;
    fill(eI,eI+30,-1);fill(cI,cI+20,-1);
    for(int e=0;e<30;e++){int m=1<<G.E[e][0]|1<<G.E[e][1];ref[e]=0;if(m&R){eI[e]=ePos.size();ePos.push_back(e);if(!(m&R2))eT.push_back(e);}
      int*col=eoR?c1:c2;int msk=eoR?R:R2;if((eoR||eo)&&(m&msk)){ // reference sticker = the one on a colour-0 face
        int a=G.E[e][0],b=G.E[e][1];int r0=(msk>>a&1)?(col[a]==0?0:1):(col[b]==0?1:0);ref[e]=r0;if((msk>>a&1)&&(msk>>b&1))assert(col[a]!=col[b]);}}
    for(int c=0;c<20;c++){int m=1<<G.C[c][0]|1<<G.C[c][1]|1<<G.C[c][2];if(m&R){cI[c]=cPos.size();cPos.push_back(c);if(!(m&R2))cT.push_back(c);}}
    nE=ePos.size();nC=cPos.size();kE=eT.size();kC=cT.size();oD=(eoR||eo)?1:2;
    pE=1;for(int i=0;i<kE;i++)pE*=(nE-i)*oD;eoBits=eo?nE-1:0;Ne=pE<<eoBits;Nc=1;for(int i=0;i<kC;i++)Nc*=(nC-i)*3;
    for(int f=0;f<12;f++)if(R>>f&1)for(int p=1;p<5;p++)if(!quarter||p==1||p==4)mv.push_back({f,p});M=mv.size();
    ppos.resize(M);flip.assign(M,0);
    for(int m=0;m<M;m++)for(int i=0;i<nE;i++){int s=2*ePos[i]+ref[ePos[i]],t=G.ep[mv[m].first][mv[m].second][s];ppos[m][i]=eI[t/2];int fl=(t%2)!=ref[t/2];if(fl)flip[m]|=1u<<i;if(eoR)assert(!fl);}
  }
  // tuple of (position,orientation) <-> index
  u64 rankT(const int*pos,const int*ori,int k,int n,int od)const{u64 r=0;for(int i=0;i<k;i++){int v=pos[i];for(int j=0;j<i;j++)v-=pos[j]<pos[i];r=(r*(n-i)+v)*od+ori[i];}return r;}
  void unrankT(u64 r,int*pos,int*ori,int k,int n,int od)const{int v[30];for(int i=k-1;i>=0;i--){ori[i]=r%od;r/=od;v[i]=r%(n-i);r/=n-i;}
    for(int i=0;i<k;i++){int x=v[i];int s[30];for(int j=0;j<i;j++)s[j]=pos[j];sort(s,s+i);for(int j=0;j<i;j++)if(x>=s[j])x++;pos[i]=x;}}
  void eNbrs(u64 e,u64*out)const{int p[30],o[30],q[30],w[30];u32 bits=0;u64 t=e;if(eo){bits=e&((1u<<eoBits)-1);t=e>>eoBits;if(__builtin_popcount(bits)&1)bits|=1u<<(nE-1);}
    unrankT(t,p,o,kE,nE,oD);
    for(int m=0;m<M;m++){for(int i=0;i<kE;i++){q[i]=ppos[m][p[i]];w[i]=oD==2?(o[i]^(flip[m]>>p[i]&1)):0;}u64 r=rankT(q,w,kE,nE,oD);
      if(eo){u32 b=bits^flip[m],nb=0;for(int i=0;i<nE;i++)nb|=(b>>i&1)<<ppos[m][i];r=r<<eoBits|(nb&((1u<<eoBits)-1));}out[m]=r;}}
  void prep(int T){
    ctab.assign(M,vector<u32>(Nc));
    for(u64 c=0;c<Nc;c++){int p[20],o[20],q[20],w[20];unrankT(c,p,o,kC,nC,3);for(int m=0;m<M;m++){for(int i=0;i<kC;i++){int t=G.cp[mv[m].first][mv[m].second][3*cPos[p[i]]+o[i]];q[i]=cI[t/3];w[i]=t%3;}ctab[m][c]=rankT(q,w,kC,nC,3);}}
    int p[30],o[30];for(int i=0;i<kE;i++)p[i]=eI[eT[i]],o[i]=0;
    // tracked sticker of edge x is its reference sticker, so solved orientation is 0
    ident_e=rankT(p,o,kE,nE,oD)<<eoBits;for(int i=0;i<kC;i++)p[i]=cI[cT[i]],o[i]=0;ident_c=rankT(p,o,kC,nC,3);
    if(Ne*M*4<=1000000000ull&&Ne<(1ull<<32)){etab.resize(Ne*M);vector<thread> th;for(int t=0;t<T;t++)th.emplace_back([&,t]{u64 o[64];for(u64 e=Ne*t/T;e<Ne*(t+1)/T;e++){eNbrs(e,o);for(int m=0;m<M;m++)etab[e*M+m]=o[m];}});for(auto&x:th)x.join();}
  }
  void nbrs(u64 e,u64*out)const{if(etab.size())for(int m=0;m<M;m++)out[m]=etab[e*M+m];else eNbrs(e,out);}
};
// exact breadth-first search. cnt[d] = states at distance d. If deep>=0, states at distance>=deep are passed to cb at the end
static bool bfs(Stage&S,int T,vector<u64>&cnt,function<void(int,const vector<u64>&,u64)> level=nullptr,bool verbose=false){
  S.prep(T);u64 W=(S.Nc+63)/64,tot=S.Ne*W;vector<u64> V(tot,0),F(tot,0),N(tot,0);vector<u8> act(S.Ne,0),nact(S.Ne,0);
  u64 total=S.Ne*S.Nc,left=total-1;F[S.ident_e*W+S.ident_c/64]=V[S.ident_e*W+S.ident_c/64]=1ull<<(S.ident_c%64);act[S.ident_e]=1;cnt.assign(1,1);u64 fr=1;
  if(level)level(0,F,W);
  u64 lastmask=S.Nc%64?(1ull<<(S.Nc%64))-1:~0ull;
  while(fr&&left){atomic<u64> nx{0},found{0};bool push=fr<left/2;const u64 B=max<u64>(1,min<u64>(4096,S.Ne/(T*8)));auto tm=chrono::steady_clock::now();
    auto work=[&]{u64 nb[64];u64 fd=0;for(;;){u64 a=nx.fetch_add(B);if(a>=S.Ne)break;u64 b=min(S.Ne,a+B);
      for(u64 e=a;e<b;e++){
        if(push){if(!act[e])continue;S.nbrs(e,nb);const u64*f=&F[e*W];
          for(int m=0;m<S.M;m++){u64 e2=nb[m];u64*n=&N[e2*W],*v=&V[e2*W];const u32*ct=S.ctab[m].data();bool any=false;
            for(u64 w=0;w<W;w++)for(u64 x=f[w];x;x&=x-1){u32 c=ct[w*64+__builtin_ctzll(x)];if(!(v[c>>6]>>(c&63)&1)&&!(__atomic_load_n(n+(c>>6),__ATOMIC_RELAXED)>>(c&63)&1)){u64 o=__atomic_fetch_or(n+(c>>6),1ull<<(c&63),__ATOMIC_RELAXED);if(!(o>>(c&63)&1))fd++;any=true;}}
            if(any)nact[e2]=1;}
        }else{u64*v=&V[e*W],*n=&N[e*W];bool un=false;for(u64 w=0;w<W;w++)if(~v[w]&(w==W-1?lastmask:~0ull)){un=true;break;}if(!un)continue;
          S.nbrs(e,nb);bool any=false;
          for(int m=0;m<S.M;m++){if(!act[nb[m]])continue;const u64*f=&F[nb[m]*W];const u32*ct=S.ctab[m].data();
            for(u64 w=0;w<W;w++){u64 u=~(v[w]|n[w]);if(w==W-1)u&=lastmask;for(u64 x=u;x;x&=x-1){int i=__builtin_ctzll(x);u32 c=ct[w*64+i];if(f[c>>6]>>(c&63)&1){n[w]|=1ull<<i;fd++;any=true;}}}}
          if(any)nact[e]=1;}
      }}found+=fd;};
    {vector<thread> th;for(int t=0;t<T;t++)th.emplace_back(work);for(auto&x:th)x.join();}
    fr=found;if(!fr)break;cnt.push_back(fr);left-=fr;
    {vector<thread> th;for(int t=0;t<T;t++)th.emplace_back([&,t]{for(u64 i=tot*t/T;i<tot*(t+1)/T;i++){V[i]|=N[i];F[i]=0;}});for(auto&x:th)x.join();}
    F.swap(N);act.swap(nact);fill(nact.begin(),nact.end(),0);
    if(level)level(cnt.size()-1,F,W);
    if(verbose){fprintf(stderr,"  d%zu %llu left %llu %.0fs %s\n",cnt.size()-1,(unsigned long long)fr,(unsigned long long)left,chrono::duration<double>(chrono::steady_clock::now()-tm).count(),push?"push":"pull");}
  }
  return left==0;}
