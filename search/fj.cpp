// fj quarter chain k target slackmax out [in] : same job as junc, with the next stage held as bitmaps (64 last-corner places per word).
#include <immintrin.h>
#include <cstdint>
typedef uint32_t u16; // inner index; 32 bits because of the orientation stage
// For a prefix state x and each known way w of solving the prefix, the set of next-stage states still over the target is ANDed.
#include "junc.h"
#include <mutex>
struct Rec{St s;int cls;};
struct Row{u8 c[4];u32 b,e;};typedef vector<Row> Rows;
struct List{Rows r;vector<u16> in;vector<u64> w;void clear(){r.clear();in.clear();w.clear();}};
static int TM=getenv("TM")?atoi(getenv("TM")):8;static size_t CAP=getenv("CAP")?atol(getenv("CAP")):200000;static u64 SMX=getenv("SMX")?atol(getenv("SMX")):50000000;
int main(int ac,char**av){bool q=atoi(av[1]);vector<int> R;{stringstream ss(av[2]);string t;while(getline(ss,t,','))R.push_back(stoi(t,0,16));}
  int k=atoi(av[3]),beta=atoi(av[4]),smax=atoi(av[5]);const char*out=av[6],*in=ac>7?av[7]:nullptr;Chain C(R,q,4);for(int i=0;i<=k;i++)C.load(i);
  Lvl&B=*C.L[k];const Stage&S=B.S;fprintf(stderr,"next: eo %d oD %d kE %d kC %d nE %d nC %d\n",S.eo,S.oD,S.kE,S.kC,S.nE,S.nC);const int EB=S.eo?S.eoBits:0,oD=S.oD;const u32 EN=1u<<EB;assert(S.oD==(S.eo?1:2)&&!S.eoR&&S.kE>=1&&S.kE<=4&&S.kC>=0&&S.kC<=3);int MB=B.M;
  vector<array<int,12>> sy;for(auto&p:symAll()){bool ok=C.eoL<0||C.eoL>=k;if(getenv("NOSYM")&&sy.size())ok=false;for(int i=0;i<=k+1&&ok;i++){int m=0;for(int f=0;f<12;f++)if(R[i]>>f&1)m|=1<<p[f];ok=m==R[i];}if(ok)sy.push_back(p);}
  vector<Rec> A;int dmax=0;u64 all=0;map<int,u64> hc;
  auto add=[&](const Rec&r,vector<Rec>&o){for(auto&p:sy){St t=conj(r.s,p);int z=memcmp(t.e,r.s.e,30);if(!z)z=memcmp(t.c,r.s.c,20);if(z<0)return;}o.push_back(r);};
  vector<u64> Ai; // single-stage prefix: indices only
  if(k==1){Lvl&a=*C.L[0];u64 N=a.S.Ne*a.S.Nc;vector<vector<u64>> part(4);vector<thread> th;for(int t=0;t<4;t++)th.emplace_back([&,t]{vector<Rec> o;for(u64 i=N*t/4;i<N*(t+1)/4;i++){int d=a.D.get(i);if(d+MB>beta){Rec r;r.s=C.solved(0);C.put(r.s,0,i/a.S.Nc,i%a.S.Nc);r.cls=d;o.clear();add(r,o);if(o.size())part[t].push_back(i);}}});for(auto&x:th)x.join();
    for(auto&p:part)Ai.insert(Ai.end(),p.begin(),p.end());for(u64 i:Ai){int d=a.D.get(i);dmax=max(dmax,d);hc[d]++;}all=Ai.size();mt19937_64 g(1);shuffle(Ai.begin(),Ai.end(),g);}
  else{FILE*f=fopen(in,"rb");int b0;if(!f||fread(&b0,4,1,f)!=1)abort();Rec r;while(fread(&r,sizeof r,1,f)==1)if(r.cls+MB>beta)add(r,A);fclose(f);if(b0+MB>beta){printf("prefix list only reaches %d: target too low\n",b0);return 1;}
    for(auto&r:A)dmax=max(dmax,r.cls),hc[r.cls]++;all=A.size();mt19937_64 g(1);shuffle(A.begin(),A.end(),g);}
  if(const char*e=getenv("PART")){size_t i,n;assert(sscanf(e,"%zu/%zu",&i,&n)==2);if(k==1){vector<u64> z;for(size_t j=i;j<Ai.size();j+=n)z.push_back(Ai[j]);Ai.swap(z);all=Ai.size();}else{vector<Rec> z;for(size_t j=i;j<A.size();j+=n)z.push_back(A[j]);A.swap(z);all=A.size();}printf("part %zu of %zu: %llu prefix states\n",i,n,(unsigned long long)all);}
  if(!all){printf("target %d: no prefix state can exceed it\nnot shown within %d: 0;\n",beta,beta);FILE*f=fopen(out,"wb");fwrite(&beta,4,1,f);fclose(f);return 0;}
  vector<unique_ptr<Chain>> alt;if(const char*e=getenv("ALT")){assert(k==1);stringstream ss(e);string t;while(getline(ss,t,',')){alt.emplace_back(new Chain({R[0],stoi(t,0,16),R[2]},q,4));alt.back()->load(0);alt.back()->load(1);}}
  int asl=getenv("ASL")?atoi(getenv("ASL")):1;atomic<u64> nalt{0};
  // layout
  const int nEs=oD*S.nE,nCs=S.kC?3*S.nC:1;u32 inN=1;for(int i=0;i+1<S.kC;i++)inN*=nCs;const u32 cN=inN;inN*=EN;u32 est[4];u32 rowsN=1;for(int i=S.kE-1;i>=0;i--){est[i]=rowsN*inN;rowsN*=nEs;}
  int tlo=max(0,beta-dmax+1-0),thi=MB+1;vector<vector<u64>> T(thi+1);for(int t=0;t<=thi;t++)if(t>=tlo-TM&&t<=MB)T[t].assign((size_t)rowsN*inN,0);
  {vector<thread> th;for(int z=0;z<4;z++)th.emplace_back([&,z]{for(u64 e=S.Ne*z/4;e<S.Ne*(z+1)/4;e++){int p[30],o[30];S.unrankT(e>>EB,p,o,S.kE,S.nE,oD);u32 base=(u32)(e&(EN-1))*cN;for(int i=0;i<S.kE;i++)base+=(oD*p[i]+o[i])*est[i];
     for(u64 c=0;c<S.Nc;c++){S.unrankT(c,p,o,S.kC,S.nC,3);u32 n=0;for(int i=0;i+1<S.kC;i++)n=n*nCs+3*p[i]+o[i];u64 b=S.kC?1ull<<(3*p[S.kC-1]+o[S.kC-1]):1;int d=B.D.get(e*S.Nc+c);for(int t=0;t<=d;t++)if(T[t].size())T[t][base+n]|=b;}}});for(auto&x:th)x.join();}
  auto tb=[&](int t)->const u64*{if(t>thi)t=thi;if(t<0)t=0;if(T[t].empty())return nullptr;return T[t].data();};
  map<int,List> L0;for(auto&[d,n]:hc){int t=beta-d+1;if(t>MB)continue;if(t<0)t=0;List&l=L0[t];const u64*tt=tb(t);assert(tt);for(u32 r=0;r<rowsN;r++){Row w;u32 x=r;for(int i=S.kE-1;i>=0;i--){w.c[i]=x%nEs;x/=nEs;}w.b=l.w.size();for(u32 n=0;n<inN;n++)if(u64 v=tt[r*(size_t)inN+n]){l.in.push_back(n);l.w.push_back(v);}w.e=l.w.size();if(w.e>w.b)l.r.push_back(w);}
    printf("prefix class %d: %llu states, next stage at %d or more: %llu words\n",d,(unsigned long long)n,t,(unsigned long long)l.w.size());}
  printf("target %d, symmetry %zu\n",beta,sy.size());fflush(stdout);
  atomic<size_t> ix{0};mutex mu;vector<Rec> surv;atomic<u64> nsurv{0},passes{0},wpass{0};auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  auto work=[&]{vector<Rec> loc;List a,b;vector<u32> im(inN);
    for(;;){size_t i=ix++;if(i>=all)break;St x;int d;if(k==1){Lvl&l=*C.L[0];x=C.solved(0);C.put(x,0,Ai[i]/l.S.Nc,Ai[i]%l.S.Nc);d=l.D.get(Ai[i]);}else x=A[i].s,d=A[i].cls;
      Wd w0;bool have=false;for(int sl=0;sl<=smax&&!have;sl++)C.words(x,0,k,sl,d,[&](const Wd&w){w0=w;have=true;return true;});if(!have){printf("no word for a prefix state\n");exit(1);}
      Wd wi=Chain::inv(w0);const List*cur=nullptr;if(w0.len==d)cur=&L0.at(beta-d+1);else{/* shorter than listed: start from the smaller tail, or done */auto it=L0.find(beta-w0.len+1);if(beta-w0.len+1>MB)continue;if(it==L0.end())cur=&L0.at(beta-d+1);else cur=&it->second;}
      bool done=false;size_t cnt=0;
      for(int sl=0;sl<=smax&&!done;sl++)C.words(x,0,k,sl,beta,[&](const Wd&w){if(k==1&&w.len<d+sl)return false;if(++cnt>CAP)return true;int t=beta-w.len+1;if(t>MB){done=true;return true;}const u64*tt=tb(t);if(!tt)return false;
          Wd u=Chain::mul(wi,w);bool id=true;for(int p:S.ePos)if(u.ep[2*p]!=2*p)id=false;for(int p:S.cPos)if(u.cp[3*p]!=3*p)id=false;if(id)return false;
          u32 em[4][60];for(int z=0;z<nEs;z++){int m=oD==2?u.ep[2*S.ePos[z/2]+(z&1)]:u.ep[2*S.ePos[z]];int v=oD==2?2*S.eI[m/2]+(m&1):S.eI[m/2];for(int j=0;j<S.kE;j++)em[j][z]=v*est[j];}
          alignas(64) u8 cm[64];for(int z=0;z<64;z++){if(S.kC&&z<nCs){int m=u.cp[3*S.cPos[z/3]+z%3];cm[z]=3*S.cI[m/3]+m%3;}else cm[z]=S.kC?63:0;}
          if(S.kC<=1)im[0]=0;else if(S.kC==2)for(int z=0;z<nCs;z++)im[z]=cm[z];else for(int y=0;y<nCs;y++)for(int z=0;z<nCs;z++)im[y*nCs+z]=cm[y]*nCs+cm[z];
          if(EB){ // orientation bits: affine map on the first nE-1 bits, the last one is their parity
            u32 img[32],fl=0;auto enc=[&](u32 b){return b&(EN-1);};for(int z=0;z<S.nE;z++){int m=u.ep[2*S.ePos[z]+S.ref[S.ePos[z]]];img[z]=1u<<S.eI[m/2];if((m&1)!=S.ref[m/2])fl|=1u<<S.eI[m/2];}
            vector<u32> eo(EN);eo[0]=enc(fl);for(u32 e=1;e<EN;e++){int z=__builtin_ctz(e);eo[e]=eo[e&(e-1)]^enc(img[z]^img[S.nE-1]);}
            for(u32 e=EN;e-->0;)for(u32 z=0;z<cN;z++)im[e*cN+z]=eo[e]*cN+(S.kC<=1?0:S.kC==2?cm[z]:cm[z/nCs]*nCs+cm[z%nCs]);}
          alignas(64) u8 cb[64];for(int z=0;z<64;z++){cb[z]=1<<(cm[z]&7);cm[z]=cm[z]>>3;}__m512i ctl=_mm512_load_si512(cm),bitm=_mm512_load_si512(cb);b.clear();size_t nw=cur->w.size();b.in.resize(nw);b.w.resize(nw);size_t n=0;const u16*ci=cur->in.data();const u64*cw=cur->w.data();u16*bi=b.in.data();u64*bw=b.w.data();passes++;wpass+=nw;
          for(const Row&r:cur->r){u32 base=0;for(int j=0;j<S.kE;j++)base+=em[j][r.c[j]];size_t n0=n;const u64*tr=tt+base;for(u32 g=r.b;g<r.e;g++){u64 v=tr[im[ci[g]]];v=_cvtmask64_u64(_mm512_test_epi8_mask(_mm512_shuffle_epi8(_mm512_set1_epi64(v),ctl),bitm))&cw[g];bi[n]=ci[g];bw[n]=v;n+=v!=0;}
            if(n>n0){Row z=r;z.b=n0;z.e=n;b.r.push_back(z);}}
          b.in.resize(n);b.w.resize(n);swap(a,b);cur=&a;if(!n){done=true;return true;}return false;});
      if(!done){vector<pair<St,int>> sv;for(const Row&r:cur->r)for(u32 g=r.b;g<r.e;g++)for(u64 v=cur->w[g];v;v&=v-1){int j=__builtin_ctzll(v);St s=C.solved(k);int cl[4];for(int z=0;z<S.kE;z++)cl[z]=r.c[z];u32 n=cur->in[g];u32 eo=n/cN;n%=cN;int cs[4]={0};if(S.kC)cs[S.kC-1]=j;for(int z=S.kC-2;z>=0;z--){cs[z]=n%nCs;n/=nCs;}for(int z=0;z<S.kC;z++)s.c[S.cT[z]]=3*S.cPos[cs[z]/3]+cs[z]%3;if(EB){if(__builtin_popcount(eo)&1)eo|=1u<<(S.nE-1);s.eo=0;for(int z=0;z<S.nE;z++)s.eo|=(eo>>z&1)<<S.ePos[z];}for(int z=0;z<S.kE;z++){int e=S.eT[z];if(oD==2)s.e[e]=2*S.ePos[cl[z]/2]+(cl[z]&1);else{int q=S.ePos[cl[z]];s.e[e]=2*q+((eo>>cl[z]&1)^S.ref[e]^S.ref[q]);}}sv.push_back({s,w0.len+C.depth(s,k)});}
        if(alt.size()){size_t n=0;nalt+=sv.size();for(auto&z:sv){St g=C.apply(z.first,wi);bool ok=false;for(int sl=0;sl<=asl&&!ok;sl++)for(auto&c:alt)if(c->words(g,0,1,sl,beta,[&](const Wd&w){return w.len+c->depth(c->apply(g,w),1)<=beta;})){ok=true;break;}if(!ok)sv[n++]=z;}sv.resize(n);if(!n)goto next;}
        // best length among the ways found
        vector<int> best(sv.size());for(size_t j=0;j<sv.size();j++)best[j]=sv[j].second;size_t c2=0;C.words(x,0,k,min(smax,1),99,[&](const Wd&w){Wd u=Chain::mul(wi,w);for(size_t j=0;j<sv.size();j++)best[j]=min(best[j],w.len+C.depth(C.apply(sv[j].first,u),k));return ++c2>300;});
        for(size_t j=0;j<sv.size();j++)loc.push_back({C.apply(sv[j].first,wi),max(best[j],beta+1)});nsurv+=sv.size();if(nsurv>SMX){printf("too many survivors after %zu of %llu\n",i,(unsigned long long)all);exit(1);}}
      next:if(i%max<u64>(1,all/20)==0){fprintf(stderr,"  %zu/%llu survivors %llu retried %.3g passes %.3g words %.3g %.0fs\n",i,(unsigned long long)all,(unsigned long long)nsurv.load(),(double)nalt,(double)passes,(double)wpass,el());}}
    lock_guard<mutex> g(mu);surv.insert(surv.end(),loc.begin(),loc.end());};
  {vector<thread> th;for(int t=0;t<4;t++)th.emplace_back(work);for(auto&x:th)x.join();}
  map<int,u64> h;for(auto&r:surv)h[r.cls]++;printf("not shown within %d: %zu;",beta,surv.size());for(auto&[d,n]:h)printf(" %d:%llu",d,(unsigned long long)n);printf("  time %.0fs\n",el());
  FILE*f=fopen(out,"wb");fwrite(&beta,4,1,f);fwrite(surv.data(),sizeof(Rec),surv.size(),f);fclose(f);}
