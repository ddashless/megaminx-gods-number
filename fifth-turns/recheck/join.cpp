// Two stages searched together. Usage: join A B C T [flip c0 c1] [opts]
// Claim checked: from every state of the faces-A stage, some word of at most T turns of faces in A solves
// every piece that faces C cannot reach (and, with flip, orients the rest).
// State = (x,y): x = placement of pieces only A reaches (not B), y = placement of pieces B reaches but not C.
// w0 = one shortest word solving x; z = y after w0. Another word w solving x sends z to z.g, g = w0^-1 w.
// (x,z) is done by w when d2(z.g) <= T-|w|. All z are run through all w by increasing length until none is left.
#include "space.h"
#include <immintrin.h>
typedef vector<u64> List; // packed: p<<32 | flipbits<<16 | corner index
static int T,tlow=0,certN=0;static FILE*certF=nullptr; static double nodeCap=4e8;
static Space*S1,*S2; static vector<u8> D1,D2; static vector<vector<u64>> bits; // bits[t]: d2<=t
static vector<List> hard; // hard[t]: z with d2>t
static int m2,facE; static u64 NC,NP; static vector<array<u8,8>> ppos; // tracked edge facelets of each p
static vector<u8> inB; // per move: face in B
static thread_local u32 HC[8]; // flip columns above bit 7 (only tests have so many)
struct Gm{u8 e[60],c[60];};
static void filter(const List&in,List&out,const Gm&g,int t){
  const Side&E=S2->E;const Side&C=S2->C;out.clear();if(t<tlow){out=in;return;}
  if(!E.flips&&in.size()<=8){const u64*B=bits[t].data();int n=E.slots.size(),k=E.home.size();
    for(u64 v:in){const u8*q=ppos[v>>32].data();u32 used=0;u64 r=0;for(int i=0;i<k;i++){int f=g.e[q[i]],s=E.spos[f/2];r=(r*(n-i)+(s-__builtin_popcount(used&((1u<<s)-1))))*2+(f&1);used|=1u<<s;}
      u64 i=r*NC+C.img(g.c,v&0xffff);if(!(B[i>>6]>>(i&63)&1))out.push_back(v);}
    return;}
  static thread_local vector<u32> gc;gc.assign(NC,~0u);
  bool full=in.size()>NC;if(full)for(u64 c=0;c<NC;c++)gc[c]=C.img(g.c,c);
  const u64*B=bits[t].data();int n=E.slots.size(),k=E.home.size();
  int sg[30],ch[30];for(int i=0;i<n;i++){int sl=E.slots[i];int f=g.e[sl*2];sg[i]=E.spos[f/2];ch[i]=(f&1)^E.frame[f/2]^E.frame[sl];}
  u32 cur=~0u;u64 base=0;u32 t0[16],t1[16],ft0=0;t0[0]=t1[0]=0;
  for(u64 v:in){u32 p=v>>32;
    if(p!=cur){cur=p;u32 used=0,used2=0;u64 r=0;const u8*q=ppos[p].data();
      for(int i=0;i<k;i++){int f=g.e[q[i]],s=E.spos[f/2];r=(r*(n-i)+(s-__builtin_popcount(used2&((1u<<s)-1))))*2+(f&1);used2|=1u<<s;used|=1u<<E.spos[q[i]/2];}
      base=r*facE;
      if(E.flips){int nf=n-k;u32 col[16];int j=0,par=0;ft0=0;u32 fr=~used2;
        int sl[16];for(int s=0;s<n;s++)if(!(used>>s&1))sl[j++]=s;
        for(int i=0;i<k;i++)par^=(q[i]^E.frame[q[i]/2]^E.frame[E.home[i]])&1;
        for(j=0;j<nf;j++){int s2=sg[sl[j]];col[j]=1u<<__builtin_popcount(fr&((1u<<s2)-1));if(ch[sl[j]])ft0^=col[j];}
        if(par)ft0^=col[nf-1];
        u32 mask=facE-1;ft0&=mask;for(j=0;j<nf-1;j++)col[j]=(col[j]^col[nf-1])&mask;
        // two half tables; more than 8 free bits only occurs in tests
        for(int i=1;i<16;i++){int b=__builtin_ctz(i);t0[i]=t0[i&(i-1)]^(b<nf-1?col[b]:0);t1[i]=t1[i&(i-1)]^(b+4<nf-1?col[b+4]:0);}
        for(j=8;j<nf-1;j++)HC[j-8]=col[j];
      }}
    u32 fb=v>>16&0xffff,c=v&0xffff;u32 nb=0;
    if(facE>1){nb=ft0^t0[fb&15]^t1[fb>>4&15];if(fb>>8){for(int b=8;b<16;b++)if(fb>>b&1)nb^=HC[b-8];}}
    u32&gg=gc[c];if(gg==~0u)gg=C.img(g.c,c);
    u64 i=(base+nb)*NC+gg;
    if(!(B[i>>6]>>(i&63)&1))out.push_back(v);
  }}
static vector<array<u64,4>> Mk; // per stage-1 state: moves changing the distance by at most -2,-1,0,1
static u64 W1=0,W2=0,ALL=0; // moves of cost 1 and 2
static u64 after[12],notB=0; // moves allowed after a turn of a face (commuting faces in one order only)
static void masks(){size_t n=S1->mf.size();for(size_t m=0;m<n;m++){if(!inB[m])notB|=1ull<<m;(cost(m)==1?W1:W2)|=1ull<<m;for(int l=0;l<12;l++){int f=S1->mf[m];if(f!=l&&!(f<l&&G.eid[f][l]==-1))after[l]|=1ull<<m;}}
  ALL=W1|W2;Mk.resize(S1->N);u64 nc=S1->C.N;
  #pragma omp parallel for
  for(u64 x=0;x<S1->N;x++){array<u64,4> a{};for(size_t m=0;m<n;m++){int d=(int)D1[(u64)S1->te[m][x/nc]*nc+S1->tc[m][x%nc]]-D1[x];for(int k=-2;k<2;k++)if(d<=k)a[k+2]|=1ull<<m;}Mk[x]=a;}}
static u64 upto(u64 x,int k){return k>=2?ALL:k<-2?0:Mk[x][k+2];}
struct Job{ int w[40];int d1;Gm inv0;bool have=false;List cur,tmp;double nodes=0;int maxL=0;u64 words=0;const List*first=nullptr;const List*only1=nullptr;int nw=0;
  alignas(64) u8 st[40][2][64]; // facelet maps of the word so far, one level per turn
  Job(){for(int i=0;i<64;i++)st[0][0][i]=st[0][1][i]=i;}
  void push(int dep,int m){int f=S1->mf[m],p=m%4+1;
#ifdef __AVX512VBMI__
    __m512i t=_mm512_maskz_loadu_epi8((1ull<<60)-1,G.em[f][p]);_mm512_store_si512(st[dep+1][0],_mm512_permutexvar_epi8(_mm512_load_si512(st[dep][0]),t));
    t=_mm512_maskz_loadu_epi8((1ull<<60)-1,G.cm[f][p]);_mm512_store_si512(st[dep+1][1],_mm512_permutexvar_epi8(_mm512_load_si512(st[dep][1]),t));
#else
    for(int i=0;i<60;i++){st[dep+1][0][i]=G.em[f][p][st[dep][0][i]];st[dep+1][1][i]=G.cm[f][p][st[dep][1][i]];}
#endif
  }
  void leaf(int n,int L){words++;Gm a;memcpy(a.e,st[n][0],60);memcpy(a.c,st[n][1],60);
    if(!have){have=true;nw=n;for(int i=0;i<60;i++){inv0.e[a.e[i]]=i;inv0.c[a.c[i]]=i;}
      first=only1?only1:&hard[max(0,min(m2,T-L))];return;}
    Gm g;for(int i:S2->E.slots){g.e[i*2]=a.e[inv0.e[i*2]];g.e[i*2+1]=a.e[inv0.e[i*2+1]];}
    for(int i:S2->C.slots)for(int o=0;o<3;o++)g.c[i*3+o]=a.c[inv0.c[i*3+o]];
    if(first){filter(*first,cur,g,min(m2,T-L));first=nullptr;}else{filter(cur,tmp,g,min(m2,T-L));cur.swap(tmp);}
    maxL=L;if(!left())nw=n;}
  size_t left()const{return !have?S2->N:first?first->size():cur.size();}
  bool dfs(u32 e,u32 c,int dep,int u,int L){ // dep turns of total cost u so far, looking for cost exactly L; true: stop
    nodes++;
    if(u==L){if(dep==0||!inB[w[dep-1]])leaf(dep,L);return left()==0;}
    if(nodes>nodeCap)return true;
    u64 x=(u64)e*S1->C.N+c;int r=L-u-D1[x];u64 a=upto(x,r-1)&W1,b=upto(x,r-2)&W2;
    if(L-u==1)a&=notB;if(L-u==2)b&=notB;if(L-u<2)b=0;u64 ok=a|b;if(dep)ok&=after[S1->mf[w[dep-1]]];
    for(;ok;ok&=ok-1){int m=__builtin_ctzll(ok);
      w[dep]=m;push(dep,m);if(dfs(S1->te[m][e],S1->tc[m][c],dep+1,u+cost(m),L))return true;}
    return false;}
};
// table-free breadth-first search for edge-only spaces with many flips
static int slow(Space&f,vector<u8>&D,vector<u64>&k){assert(f.C.N==1);D.assign(f.N,255);D[f.solved()]=0;k.assign(1,1);u64 tot=1;
  for(int d=0;tot<f.N;d++){u64 add=0;bool back=tot>f.N/2;
    #pragma omp parallel for schedule(dynamic,4096) reduction(+:add)
    for(u64 e=0;e<f.N;e++){if(D[e]!=(back?255:d))continue;for(int F:f.F)for(int p=1;p<5;p++)if(cost(p-1)==1){u64 t=f.E.img(G.em[F][p],e);
        if(back){if(D[t]==d){D[e]=d+1;add++;goto nx;}}else if(D[t]==255&&__sync_bool_compare_and_swap(&D[t],255,d+1))add++;}nx:;}
    assert(add);k.push_back(add);tot+=add;}
  return k.size()-1;}
#include <algorithm>
int main(int argc,char**argv){
  int A=strtol(argv[1],0,16),B=strtol(argv[2],0,16),C=strtol(argv[3],0,16);T=atoi(argv[4]);int c0=-1,c1=-1;u32 s1e=0,s1c=0,s2e=0,s2c=0;const char*dump=0,*resf=0;double frac=1;int only=-1;long long onlyx=-1;bool exact=false;
  for(int i=5;i<argc;i++){string s=argv[i];if(s=="flip"){c0=atoi(argv[++i]);c1=atoi(argv[++i]);}else if(s=="cap")nodeCap=atof(argv[++i]);else if(s=="dump")dump=argv[++i];
    else if(s=="skip"){s1e=strtoul(argv[++i],0,16);s1c=strtoul(argv[++i],0,16);s2e=strtoul(argv[++i],0,16);s2c=strtoul(argv[++i],0,16);}
    else if(s=="frac")frac=atof(argv[++i]);else if(s=="only")only=atoi(argv[++i]);else if(s=="resume")resf=argv[++i];else if(s=="fifth")FIFTH=true;else if(s=="exact")exact=true;else if(s=="x")onlyx=atoll(argv[++i]);else if(s=="tlow")tlow=atoi(argv[++i]);else if(s=="cert"){certN=atoi(argv[++i]);certF=fopen(argv[++i],"w");}}
  Space a(A,B,-1,-1,s1e,s1c),b(B,C,c0,c1,s2e,s2c);S1=&a;S2=&b;a.tables();b.tables();for(int f:a.mf)inB.push_back(B>>f&1);vector<u64>k1,k2;int m1=bfs(a,D1,k1);m2=bfs(b,D2,k2);
  if(!certN){b.te.clear();b.te.shrink_to_fit();}
  printf("%03x>%03x>%03x N1=%llu N2=%llu product %.6g maxima %d+%d=%d, T=%d\n",A,B,C,(unsigned long long)a.N,(unsigned long long)b.N,(double)a.N*b.N,m1,m2,m1+m2,T);fflush(stdout);
  if(exact){ // full search over both stages at once
    Space f(A,C,c0,c1,s1e|s2e,s1c|s2c);vector<u8>D;vector<u64>k;int m;if(f.E.N<5000000){f.tables();m=bfs(f,D,k);}else m=slow(f,D,k);assert(f.N==a.N*b.N);printf("exact: N=%llu max %d :",(unsigned long long)f.N,m);u64 tot=0;for(u64 v:k)printf(" %llu",(unsigned long long)v);
    for(int d=T+1;d<=m;d++)tot+=k[d];printf("\nexact number beyond T: %llu\n",(unsigned long long)tot);fflush(stdout);}
  NC=b.C.N;facE=b.E.fac;NP=b.E.N/facE;ppos.resize(NP);assert(NC<65536&&facE<=65536);
  for(u64 p=0;p<NP;p++){u8 t[16]={0};u32 fl;b.E.unrank(p*facE,t,fl);memcpy(ppos[p].data(),t,8);}
  int lo=max(0,T-m1);bits.resize(m2+1);hard.resize(m2+1);
  for(int t=tlow;t<=m2;t++){bits[t].assign(b.N/64+1,0);
    #pragma omp parallel for
    for(u64 w=0;w<=b.N/64;w++){u64 v=0;for(int j=0;j<64&&w*64+j<b.N;j++)v|=(u64)(D2[w*64+j]<=t)<<j;bits[t][w]=v;}}
  for(int t=lo;t<=m2;t++){u64 k=0;for(int d=t+1;d<=m2;d++)k+=k2[d];hard[t].reserve(k);}
  for(u64 z=0;z<b.N;z++)if(D2[z]>lo){u64 e=z/NC;u64 v=(e/facE)<<32|(e%facE)<<16|z%NC;for(int t=lo;t<D2[z];t++)hard[t].push_back(v);}
  if(!certN)vector<u8>().swap(D2);
  vector<u32> xs;for(u64 x=0;x<a.N;x++)if(D1[x]+m2>T&&(only<0||D1[x]==only)&&(onlyx<0||(long long)x==onlyx))xs.push_back(x);
  masks();
  {mt19937_64 r(12345);shuffle(xs.begin(),xs.end(),r);} // random order gives honest progress estimates
  u64 n=xs.size()*frac;printf("stage-1 states needing work: %zu, doing %llu\n",xs.size(),(unsigned long long)n);fflush(stdout);
  // resume file: indices (in the shuffled order) of stage-1 states already finished with nothing left
  vector<char> fin(xs.size(),0);u64 nfin=0;if(resf){if(FILE*r=fopen(resf,"rb")){u32 q;while(fread(&q,4,1,r)==1)if(q<fin.size()&&!fin[q]){fin[q]=1;nfin++;}fclose(r);}}
  FILE*rf=resf?fopen(resf,"ab"):0;if(nfin)printf("resumed: %llu already finished\n",(unsigned long long)nfin);
  double t0=omp_get_wtime();u64 left=0,badx=0,done=0;map<int,array<u64,3>> st;double nn=0;FILE*df=dump?fopen(dump,"w"):0;double tl=t0;
  #pragma omp parallel for schedule(dynamic,1)
  for(u64 q=0;q<n;q++){if(fin[q])continue;u64 x=xs[q];Job J;J.d1=D1[x];
    if(onlyx>=0){ // one hard state: whole word lengths, split over all threads by the first two turns
      nodeCap=1e18;int L=J.d1;for(;L<=T&&J.left()&&J.nodes<3e7;L++){u64 w0=J.words;J.dfs(x/a.C.N,x%a.C.N,0,0,L);printf("  L=%d: %llu words, left %zu, %.0fs\n",L,(unsigned long long)(J.words-w0),J.left(),omp_get_wtime()-t0);fflush(stdout);}
      for(;L<=T&&J.left();L++){vector<array<int,2>> pre;for(size_t m=0;m<a.mf.size();m++)for(size_t k=0;k<a.mf.size();k++)if(after[a.mf[m]]>>k&1)pre.push_back({(int)m,(int)k});
        assert(J.have&&!J.first&&L>=4);List now=J.cur;u64 W=0;double N=0;
        #pragma omp parallel for schedule(dynamic,1) num_threads(omp_get_num_procs()) reduction(+:W,N)
        for(size_t i=0;i<pre.size();i++){Job K;K.d1=J.d1;K.inv0=J.inv0;K.have=true;
          #pragma omp critical(now)
          K.cur=now;
          if(K.cur.empty())continue;u32 e=x/a.C.N,c=x%a.C.N;for(int j=0;j<2;j++){int m=pre[i][j];K.w[j]=m;K.push(j,m);e=a.te[m][e];c=a.tc[m][c];}
          int u=cost(pre[i][0])+cost(pre[i][1]);if(D1[(u64)e*a.C.N+c]>L-u)continue;K.dfs(e,c,2,u,L);W+=K.words;N+=K.nodes;
          #pragma omp critical(now)
          {List t;for(u64 v:now)if(find(K.cur.begin(),K.cur.end(),v)!=K.cur.end())t.push_back(v);if(t.size()<now.size()){printf("  length %d solves one: left %zu, %.0fs\n",L,t.size(),omp_get_wtime()-t0);fflush(stdout);}now=t;}}
        J.cur=now;J.words+=W;J.nodes+=N;J.maxL=L;printf("  L=%d: %llu words, left %zu, %.0fs\n",L,(unsigned long long)W,J.left(),omp_get_wtime()-t0);fflush(stdout);}
    }else
    for(int L=J.d1;L<=T&&J.left();L++){if(J.dfs(x/a.C.N,x%a.C.N,0,0,L)){break;}}
    if(certN&&J.have&&!J.left()){ // write one fully expanded solution of a random hard state of this x
      const List&H=hard[max(0,min(m2,T-J.d1))];
      #pragma omp critical(cert)
      if(certN>0&&!H.empty()){certN--;static mt19937_64 rr(777);List one(1,H[rr()%H.size()]);Job K;K.d1=J.d1;
        K.first=nullptr;for(int L=K.d1;L<=T&&K.left();L++){K.only1=&one;K.dfs(x/a.C.N,x%a.C.N,0,0,L);if(!K.left())break;}
        u64 v=one[0];u8 qe[16],qc[16];u32 fl,f2;b.E.unrank((v>>32)*facE+(v>>16&0xffff),qe,fl);b.C.unrank(v&0xffff,qc,f2);
        // whole-puzzle state after w0: tracked pieces from z, other slots filled in order with the flips of z
        u8 ze[60],zc[60];for(int i=0;i<60;i++)ze[i]=zc[i]=i;
        vector<int> freeS,freeP;for(int s:b.E.slots){bool u=false,h=false;for(size_t i=0;i<b.E.home.size();i++){u|=qe[i]/2==s;h|=b.E.home[i]==s;}if(!u)freeS.push_back(s);if(!h)freeP.push_back(s);}
        for(size_t i=0;i<b.E.home.size();i++)for(int o=0;o<2;o++)ze[b.E.home[i]*2+o]=qe[i]^o;
        for(size_t i=0;i<freeS.size();i++){int s=freeS[i],p=freeP[i],o=(fl>>b.E.spos[s]&1)^b.E.frame[s]^b.E.frame[p];for(int j=0;j<2;j++)ze[p*2+j]=s*2+(j^o);}
        freeS.clear();freeP.clear();for(int s:b.C.slots){bool u=false,h=false;for(size_t i=0;i<b.C.home.size();i++){u|=qc[i]/3==s;h|=b.C.home[i]==s;}if(!u)freeS.push_back(s);if(!h)freeP.push_back(s);}
        for(size_t i=0;i<b.C.home.size();i++)for(int o=0;o<3;o++)zc[b.C.home[i]*3+o]=qc[i]/3*3+(qc[i]+o)%3;
        for(size_t i=0;i<freeS.size();i++)for(int o=0;o<3;o++)zc[freeP[i]*3+o]=freeS[i]*3+o;
        for(int i=0;i<60;i++)fprintf(certF,"%d ",J.inv0.e[ze[i]]);for(int i=0;i<60;i++)fprintf(certF,"%d ",J.inv0.c[zc[i]]);fprintf(certF,"|");
        u8 pe[60],pc[60];for(int i=0;i<60;i++){pe[i]=J.inv0.e[ze[i]];pc[i]=J.inv0.c[zc[i]];}
        for(int j=0;j<K.nw;j++){int m=K.w[j],f=S1->mf[m],p=m%4+1;fprintf(certF," %d:%d",f,p);for(int i=0;i<60;i++){pe[i]=G.em[f][p][pe[i]];pc[i]=G.cm[f][p][pc[i]];}}
        // finish with a shortest stage-2 word read off the distance table
        u8 te[16]={0},tc[16]={0};u32 tf=0;for(size_t i=0;i<b.E.home.size();i++)te[i]=pe[b.E.home[i]*2];for(size_t i=0;i<b.C.home.size();i++)tc[i]=pc[b.C.home[i]*3];
        if(b.E.flips)for(int s:b.E.slots){int q=pe[s*2];tf|=(u32)((q&1)^b.E.frame[q/2]^b.E.frame[s])<<b.E.spos[q/2];}
        u64 e=b.E.rank(te,tf),c=b.C.rank(tc,0);while(D2[e*NC+c]){int d=D2[e*NC+c];size_t m=0;for(;m<b.mf.size();m++)if(cost(m)==1&&D2[(u64)b.te[m][e]*NC+b.tc[m][c]]==d-1)break;
          fprintf(certF," %d:%zu",b.mf[m],m%4+1);e=b.te[m][e];c=b.tc[m][c];}
        fprintf(certF,"\n");fflush(certF);}}
    #pragma omp critical
    {done++;auto&s=st[J.d1];s[0]++;s[1]+=J.words;nn+=J.nodes;s[2]=max(s[2],(u64)J.maxL);
     if(rf&&!J.left()){u32 q4=q;fwrite(&q4,4,1,rf);}
     if(J.left()){badx++;printf("  x %u d1 %d: %zu left, nodes %.3g, %s\n",xs[q],J.d1,J.left(),J.nodes,J.nodes>nodeCap?"STOPPED BY NODE CAP":"all words tried");left+=J.left();if(df&&J.have){const List&l=J.first?*J.first:J.cur;
        // write the real state: facelets of all tracked pieces (stage 1 then stage 2), flips of the rest
        u8 pe[16],pc[16];u32 f;a.E.unrank(x/a.C.N,pe,f);a.C.unrank(x%a.C.N,pc,f);
        string h;char u[16];for(size_t i=0;i<a.E.home.size();i++){sprintf(u,"%d:%d ",a.E.home[i]*2,pe[i]);h+=u;}h+="/ ";for(size_t i=0;i<a.C.home.size();i++){sprintf(u,"%d:%d ",a.C.home[i]*3,pc[i]);h+=u;}
        for(u64 v:l){u8 qe[16],qc[16];u32 fl;b.E.unrank((v>>32)*facE+(v>>16&0xffff),qe,fl);b.C.unrank(v&0xffff,qc,f);b.E.act(J.inv0.e,qe,fl);b.C.act(J.inv0.c,qc,f);
          // note: act() maps flips only between B slots, so flips are written in the frame after w0 instead
          fprintf(df,"%llu %llu | %s| ",(unsigned long long)x,(unsigned long long)v,h.c_str());for(size_t i=0;i<b.E.home.size();i++)fprintf(df,"%d:%d ",b.E.home[i]*2,qe[i]);fprintf(df,"/ ");for(size_t i=0;i<b.C.home.size();i++)fprintf(df,"%d:%d ",b.C.home[i]*3,qc[i]);fprintf(df,"\n");}
        fflush(df);}}
     double now=omp_get_wtime();if(now-tl>60){tl=now;if(rf)fflush(rf);printf("  %llu/%llu x done, %.0fs, left %llu in %llu x\n",(unsigned long long)done,(unsigned long long)n,now-t0,(unsigned long long)left,(unsigned long long)badx);fflush(stdout);}}
  }
  if(rf)fclose(rf);printf("finished this time %llu + earlier %llu = %llu of %llu\n",(unsigned long long)done,(unsigned long long)nfin,(unsigned long long)(done+nfin),(unsigned long long)n);
  for(auto&s:st)printf("  d1=%d: %llu x, %.1f words each, longest word used %llu\n",s.first,(unsigned long long)s.second[0],(double)s.second[1]/s.second[0],(unsigned long long)s.second[2]);
  printf("nodes %.3g\n",nn);printf("RESULT T=%d: states left %llu in %llu x, %.0fs%s\n",T,(unsigned long long)left,(unsigned long long)badx,omp_get_wtime()-t0,n==xs.size()&&only<0&&onlyx<0?"":" (PARTIAL RUN)");
}
