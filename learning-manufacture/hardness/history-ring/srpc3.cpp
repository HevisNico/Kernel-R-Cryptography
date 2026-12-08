// srpc3: same algorithm as srpc.cpp (exact degree-D PC closure in the Stanley-Reisner ring of a flag complex),
// faster engine: all faces of size <= D are enumerated and numbered in graded-lex order (size blocks appended
// as D grows, so numbers are stable); the reduction accumulator is a dense coefficient array plus a 3-level
// bitmap of nonzeros, so "next largest nonzero column" is a few word operations instead of a heap.
// Lead-only reduction; pivot rows normalised to lead coefficient 1. Same input / output as srpc.
// Usage: srpc3 p Dmax [maxfaces] [maxsec]
#include <bits/stdc++.h>
using namespace std;
typedef unsigned __int128 u128;
static int P, NV, DMAX, AW; static vector<vector<uint64_t>> adj; static vector<int> vrank; static int RB=8;
struct H128 { size_t operator()(const u128&x) const { uint64_t a=(uint64_t)x,b=(uint64_t)(x>>64); uint64_t h=a*0x9E3779B97F4A7C15ULL ^ (b*0xC2B2AE3D27D4EB4FULL); return h^(h>>29); } };
static inline int msize(u128 m){int s=0; while(s<8 && ((m>>(16*s))&0xffff)) s++; return s;}
static inline int mvar(u128 m,int i){return (int)((m>>(16*i))&0xffff)-1;}
static inline bool conf(int a,int b){return (adj[a][b>>6]>>(b&63))&1;}
static bool mulvar(u128 m,int j,u128&out){ int s=msize(m); int v[8]; for(int i=0;i<s;i++){v[i]=mvar(m,i); if(v[i]==j){out=m;return true;} if(conf(v[i],j)) return false;}
  if(s>=8) {fprintf(stderr,"deg>8\n"); exit(1);} int w[9],k=0; bool ins=false; for(int i=0;i<s;i++){ if(!ins && j<v[i]){w[k++]=j;ins=true;} w[k++]=v[i]; } if(!ins) w[k++]=j;
  u128 r=0; for(int i=0;i<k;i++) r|=((u128)(w[i]+1))<<(16*i); out=r; return true; }
static uint64_t mkey(u128 m){ int s=msize(m); int r[8]; for(int i=0;i<s;i++) r[i]=vrank[mvar(m,i)]; sort(r,r+s,greater<int>()); uint64_t k=0; for(int i=0;i<s;i++) k|=(uint64_t)r[i]<<(61-RB*(i+1)); return k; }
static unordered_map<u128,uint32_t,H128> pos; static vector<u128> mono; static vector<uint8_t> msz; static vector<uint64_t> blockStart;
static void addBlock(int k){ // enumerate faces of size k, sort by glex key, append
  vector<u128> fs; vector<int> cur;
  function<void(int)> rec=[&](int start){ if((int)cur.size()==k){ u128 m=0; for(int q=0;q<k;q++) m|=((u128)(cur[q]+1))<<(16*q); fs.push_back(m); return; }
    for(int v=start; v<NV; v++){ bool ok=true; for(int u:cur) if(conf(u,v)){ok=false;break;} if(!ok) continue; cur.push_back(v); rec(v+1); cur.pop_back(); } };
  rec(0); vector<pair<uint64_t,u128>> ks; ks.reserve(fs.size()); for(auto m:fs) ks.push_back({mkey(m),m}); sort(ks.begin(),ks.end());
  blockStart.push_back(mono.size()); pos.reserve(mono.size()+ks.size()); for(auto&p:ks){ pos.emplace(p.second,(uint32_t)mono.size()); mono.push_back(p.second); msz.push_back(k); } }
// accumulator
static vector<uint8_t> acc; static vector<uint64_t> L0,L1,L2;
static inline void setnz(uint32_t c){ L0[c>>6]|=1ULL<<(c&63); L1[c>>12]|=1ULL<<((c>>6)&63); L2[c>>18]|=1ULL<<((c>>12)&63); }
static inline void clr(uint32_t c){ L0[c>>6]&=~(1ULL<<(c&63)); if(!L0[c>>6]){ L1[c>>12]&=~(1ULL<<((c>>6)&63)); if(!L1[c>>12]) L2[c>>18]&=~(1ULL<<((c>>12)&63)); } }
static inline long top(){ for(long w2=(long)L2.size()-1; w2>=0; w2--) if(L2[w2]){ long w1=w2*64+63-__builtin_clzll(L2[w2]); long w0=w1*64+63-__builtin_clzll(L1[w1]); return w0*64+63-__builtin_clzll(L0[w0]); } return -1; }
static long hint2=0; static bool FULLRED=getenv("FULLRED")!=nullptr; static long long QMAX=getenv("QMAX")?atoll(getenv("QMAX")):60000, MEMMAX=getenv("MEMMAX")?atoll(getenv("MEMMAX")):2500000000LL; static double SATR=getenv("SATR")?atof(getenv("SATR")):0.25; static bool denseRef=false, usedDense=false; static long long FALSE_TRIG=getenv("FTRIG")?atoll(getenv("FTRIG")):256; // L2 is small; scanning it is cheap
struct Row { vector<uint32_t> c; vector<uint8_t> v; };
static vector<Row> rows; static vector<int> pivot; static int INV[256];
static inline void addto(uint32_t c,uint8_t a){ if(P==2){ acc[c]^=a; } else { acc[c]=(uint8_t)((acc[c]+a)%P); } if(acc[c]) setnz(c); else clr(c); }
static int reduce_insert(const vector<pair<uint32_t,uint8_t>>& in){
  for(auto&t:in) addto(t.first,t.second);
  Row out;
  while(true){ long c=top(); if(c<0) break; uint8_t a=acc[c]; int pr=pivot[c];
    if(pr>=0){ Row&b=rows[pr]; uint8_t f=a; // lead coef of b is 1
      acc[c]=0; clr(c); uint8_t nf=(uint8_t)((P-f)%P);
      for(size_t i=1;i<b.c.size();i++) addto(b.c[i],(uint8_t)(nf*b.v[i]%P)); }
    else { // new lead
      if(!FULLRED){ while(true){ long d=top(); if(d<0) break; out.c.push_back(d); out.v.push_back(acc[d]); acc[d]=0; clr(d); } break; }
      out.c.push_back(c); out.v.push_back(a); acc[c]=0; clr(c);
      // full reduction of the tail: continue, keeping non-pivot columns
      while(true){ long d=top(); if(d<0) break; uint8_t a2=acc[d]; int p2=pivot[d]; acc[d]=0; clr(d);
        if(p2>=0){ Row&b=rows[p2]; uint8_t nf=(uint8_t)((P-a2)%P); for(size_t i=1;i<b.c.size();i++) addto(b.c[i],(uint8_t)(nf*b.v[i]%P)); }
        else { out.c.push_back(d); out.v.push_back(a2); } }
      break; } }
  if(out.c.empty()) return -1;
  uint8_t il=INV[out.v[0]]; for(auto&x:out.v) x=(uint8_t)(x*il%P);
  pivot[out.c[0]]=rows.size(); int ls=msz[out.c[0]]; rows.push_back(move(out)); return ls; }
// Monte Carlo membership filter: K random functionals vanishing on the current span (stale ones vanish on a
// subspace of it, which is still sound). A product w with u(w)=0 for all K functionals is declared to lie in the
// span (error probability p^-K per test: 2^-64 over F2, 3^-40 over F3); otherwise it is reduced exactly.
// A declared refutation is always an exact derivation of 1; only non-refutations carry the p^-K error.
static const int K3=40; static vector<uint64_t> U2; static vector<array<uint8_t,K3>> U3; static mt19937_64 RNG(987654321ULL);
static long long nTestZero=0,nFalse=0,nNew=0,nRecomp=0,falseSince=0;
static void recompute(){ size_t n=mono.size(); nRecomp++; falseSince=0;
  if(P==2){ U2.assign(n,0); for(size_t c=0;c<n;c++){ int pr=pivot[c]; if(pr<0) U2[c]=RNG(); else { const Row&R=rows[pr]; uint64_t x=0; for(size_t i=1;i<R.c.size();i++) x^=U2[R.c[i]]; U2[c]=x; } } }
  else { U3.assign(n,array<uint8_t,K3>{}); for(size_t c=0;c<n;c++){ int pr=pivot[c]; if(pr<0){ for(int k=0;k<K3;k++) U3[c][k]=RNG()%P; } else { const Row&R=rows[pr]; int x[K3]={0}; for(size_t i=1;i<R.c.size();i++){ auto&u=U3[R.c[i]]; int v=R.v[i]; for(int k=0;k<K3;k++) x[k]+=v*u[k]; } for(int k=0;k<K3;k++) U3[c][k]=(uint8_t)((P*1000-x[k])%P); } } } }
static bool inSpanTest(const vector<pair<uint32_t,uint8_t>>& in){ if(getenv("NOFILTER")) return false;
  if(P==2){ uint64_t x=0; for(auto&t:in) if(t.second&1) x^=U2[t.first]; return x==0; }
  int x[K3]={0}; for(auto&t:in){ auto&u=U3[t.first]; for(int k=0;k<K3;k++) x[k]+=t.second*u[k]; } for(int k=0;k<K3;k++) if(x[k]%P) return false; return true; }

// ---------------- dense quotient mode ----------------
// Once the number q of non-pivot faces is small, keep NF(c) in V_D/C for every face c as a dense vector over the
// live (non-pivot) faces. A product w lies in C iff sum coef*NF(c) = 0 (exact). Otherwise eliminate its largest
// live coordinate k from every NF (graded-glex largest, so NF(c) stays supported on live faces < c and the
// pivot rows c - NF(c) form an echelon basis again). If w's NF has no top-degree coordinate, it gives a new
// element u of C cap V_{D-1}, which is queued for multiplication. Refuted iff NF(1) = 0.
static int Wd=0, PL=1; static vector<uint64_t> NFv; static vector<uint32_t> coordCol; static vector<char> live;
static inline uint64_t* nfp(size_t c,int pl){ return &NFv[(c*PL+pl)*(size_t)Wd]; }
static void f3add(uint64_t* ap,uint64_t* an,const uint64_t* bp,const uint64_t* bn){ for(int w=0;w<Wd;w++){ uint64_t a1=ap[w],a2=an[w],b1=bp[w],b2=bn[w]; uint64_t az=~(a1|a2), bz=~(b1|b2);
    uint64_t s1=(az&b1)|(a1&bz)|(a2&b2), s2=(az&b2)|(a2&bz)|(a1&b1); ap[w]=s1; an[w]=s2; } }
static long long nDenseNew=0,nDenseZero=0,nDenseLow=0;
static bool denseClosure(int D, deque<vector<pair<uint32_t,uint8_t>>>& Q, double maxsec, function<double()> el){
  size_t nf=mono.size(); coordCol.clear(); live.assign(nf,0); vector<int> coordOf(nf,-1);
  for(size_t c=0;c<nf;c++) if(pivot[c]<0){ coordOf[c]=coordCol.size(); coordCol.push_back(c); live[c]=1; }
  int q=coordCol.size(); Wd=(q+63)/64; PL=(P==2)?1:2; NFv.assign(nf*PL*(size_t)Wd,0);
  fprintf(stderr,"    dense mode: q=%d faces=%zu mem=%.0fMB queue=%zu\n",q,nf,NFv.size()*8.0/1e6,Q.size());
  for(size_t c=0;c<nf;c++){ if(live[c]){ int k=coordOf[c]; nfp(c,0)[k>>6]|=1ULL<<(k&63); continue; }
    const Row&R=rows[pivot[c]]; // c = -sum tail coef * tail  (mod C)
    for(size_t i=1;i<R.c.size();i++){ uint32_t t=R.c[i]; uint8_t a=(uint8_t)((P-R.v[i])%P);
      if(P==2){ uint64_t*d=nfp(c,0),*s2=nfp(t,0); for(int w=0;w<Wd;w++) d[w]^=s2[w]; }
      else { if(a==1) f3add(nfp(c,0),nfp(c,1),nfp(t,0),nfp(t,1)); else f3add(nfp(c,0),nfp(c,1),nfp(t,1),nfp(t,0)); } } }
  vector<uint64_t> vp(Wd),vn(Wd);
  auto zeroOne=[&](){ for(int pl=0;pl<PL;pl++){ uint64_t*a=nfp(0,pl); for(int w=0;w<Wd;w++) if(a[w]) return false; } return true; };
  if(zeroOne()) return true;
  auto process=[&](const vector<pair<uint32_t,uint8_t>>& in)->int{ // returns 1 refuted
    fill(vp.begin(),vp.end(),0); fill(vn.begin(),vn.end(),0);
    for(auto&t:in){ uint8_t a=t.second%P; if(!a) continue; if(P==2){ const uint64_t*s2=nfp(t.first,0); for(int w=0;w<Wd;w++) vp[w]^=s2[w]; }
      else { if(a==1) f3add(vp.data(),vn.data(),nfp(t.first,0),nfp(t.first,1)); else f3add(vp.data(),vn.data(),nfp(t.first,1),nfp(t.first,0)); } }
    int k=-1; for(int w=Wd-1;w>=0;w--){ uint64_t x=vp[w]|vn[w]; if(x){ k=w*64+63-__builtin_clzll(x); break; } }
    if(k<0){ nDenseZero++; return 0; }
    nDenseNew++; uint32_t kc=coordCol[k]; bool low = msz[kc]<=D-1; uint8_t vk = ((vp[k>>6]>>(k&63))&1)?1:2;
    if(low){ nDenseLow++; vector<pair<uint32_t,uint8_t>> u; for(int i=0;i<=k;i++){ uint8_t a=((vp[i>>6]>>(i&63))&1)?1:(((vn[i>>6]>>(i&63))&1)?2:0); if(a) u.push_back({coordCol[i],a}); } Q.push_back(u); }
    // eliminate coordinate k
    for(size_t c=0;c<nf;c++){ uint64_t*a0=nfp(c,0); uint64_t bit=1ULL<<(k&63); int w0=k>>6;
      if(P==2){ if(a0[w0]&bit) for(int w=0;w<Wd;w++) a0[w]^=vp[w]; }
      else { uint64_t*a1=nfp(c,1); uint8_t ck = (a0[w0]&bit)?1:((a1[w0]&bit)?2:0); if(!ck) continue; uint8_t alpha=(uint8_t)(ck*vk%3); // ck/vk = ck*vk (vk^-1=vk)
        if(alpha==1) f3add(a0,a1,vn.data(),vp.data()); else f3add(a0,a1,vp.data(),vn.data()); } }
    live[kc]=0; return zeroOne()?1:0; };
  vector<pair<uint32_t,uint8_t>> in; double lastp=el();
  while(!Q.empty()){ auto u=Q.front(); Q.pop_front();
    for(int j=0;j<NV;j++){ in.clear(); for(auto&t:u){ u128 nm; if(!mulvar(mono[t.first],j,nm)) continue; in.push_back({pos.at(nm),t.second}); }
      if(in.empty()) continue; if(process(in)) return true; }
    if(el()>maxsec) throw runtime_error("timeout");
    if(getenv("PROG") && el()-lastp>10){ lastp=el(); fprintf(stderr,"    dense t=%.0f queue=%zu new=%lld low=%lld zero=%lld\n",el(),Q.size(),nDenseNew,nDenseLow,nDenseZero); } }
  return false; }
static void denseToRows(int D, vector<char>& done){ // rebuild the RREF echelon basis c - NF(c) of C_D
  size_t nf=mono.size(); int q=coordCol.size(); rows.clear(); fill(pivot.begin(),pivot.end(),-1); done.clear();
  for(size_t c=0;c<nf;c++){ if(live[c]) continue; Row R; R.c.push_back(c); R.v.push_back(1);
    for(int k=q-1;k>=0;k--){ uint8_t a=((nfp(c,0)[k>>6]>>(k&63))&1)?1:((PL>1 && ((nfp(c,1)[k>>6]>>(k&63))&1))?2:0); if(a){ R.c.push_back(coordCol[k]); R.v.push_back((uint8_t)((P-a)%P)); } }
    pivot[c]=rows.size(); rows.push_back(R); done.push_back(msz[c]<=D-1); }
  NFv.clear(); NFv.shrink_to_fit(); }
static void growAcc(){ size_t n=mono.size()+64; acc.resize(n,0); L0.resize(n/64+2,0); L1.resize(n/4096+2,0); L2.resize(n/262144+2,0); pivot.resize(n,-1); }
int main(int argc,char**argv){
  P=atoi(argv[1]); DMAX=atoi(argv[2]); long long maxfaces = argc>3? atoll(argv[3]) : 60000000LL; double maxsec = argc>4? atof(argv[4]) : 1e9;
  for(int a=1;a<P;a++) for(int b=1;b<P;b++) if(a*b%P==1) INV[a]=b;
  int nconf,nax; if(scanf("%d %d %d",&NV,&nconf,&nax)!=3) return 1; AW=(NV+63)/64; adj.assign(NV,vector<uint64_t>(AW,0));
  for(int i=0;i<nconf;i++){int a,b; if(scanf("%d %d",&a,&b)!=2) return 1; adj[a][b>>6]|=1ULL<<(b&63); adj[b][a>>6]|=1ULL<<(a&63);}
  vector<vector<pair<u128,int>>> ax(nax);
  for(int i=0;i<nax;i++){int nt; if(scanf("%d",&nt)!=1) return 1; for(int t=0;t<nt;t++){int cf,k; if(scanf("%d %d",&cf,&k)!=2) return 1; vector<int> vs(k); for(auto&x:vs) if(scanf("%d",&x)!=1) return 1; sort(vs.begin(),vs.end()); vs.erase(unique(vs.begin(),vs.end()),vs.end());
      bool zero=false; for(size_t a=0;a<vs.size();a++) for(size_t b=a+1;b<vs.size();b++) if(conf(vs[a],vs[b])) zero=true; if(zero) continue;
      u128 m=0; for(size_t q=0;q<vs.size();q++) m|=((u128)(vs[q]+1))<<(16*q); ax[i].push_back({m,((cf%P)+P)%P}); } }
  { vector<vector<int>> lin(nax); for(int i=0;i<nax;i++) for(auto&t:ax[i]) if(msize(t.first)==1) lin[i].push_back(mvar(t.first,0));
    vector<int> mv(NV,-1), ma(nax,-1);
    function<bool(int,vector<char>&)> aug=[&](int a,vector<char>&vis)->bool{ for(int v:lin[a]) if(!vis[v]){ vis[v]=1; if(mv[v]<0||aug(mv[v],vis)){ mv[v]=a; ma[a]=v; return true; } } return false; };
    if(getenv("SDR")) for(int a=0;a<nax;a++){ vector<char> vis(NV,0); aug(a,vis); }
    vrank.assign(NV,0); int r=1; for(int v=0;v<NV;v++) if(mv[v]<0) vrank[v]=r++; for(int a=0;a<nax;a++) if(ma[a]>=0) vrank[ma[a]]=r++;
    RB=1; while((1<<RB)<=NV) RB++; if(RB*DMAX>61){ fprintf(stderr,"key overflow\n"); return 1; } }
  auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  addBlock(0); growAcc();
  int refutedAt=-1, lastD=0; vector<long long> lastH; vector<char> done; bool aborted=false;
  for(int D=1; D<=DMAX; D++){
    addBlock(D); if((long long)mono.size()>maxfaces){ aborted=true; printf("ABORT faces=%zu at D=%d\n",mono.size(),D); break; } growAcc();
    for(int i=0;i<nax;i++){ int dg=0; for(auto&t:ax[i]) dg=max(dg,msize(t.first)); if(dg!=D && !(D==1 && dg==0)) continue;
      vector<pair<uint32_t,uint8_t>> in; for(auto&t:ax[i]) if(t.second) in.push_back({pos.at(t.first),(uint8_t)t.second}); reduce_insert(in); }
    if(pivot[0]>=0){ refutedAt=D; break; }
    deque<int> wl[9]; done.resize(rows.size(),0); recompute();
    for(size_t r=0;r<rows.size();r++) if(!done[r] && msz[rows[r].c[0]]<=D-1) wl[msz[rows[r].c[0]]].push_back(r);
    vector<pair<uint32_t,uint8_t>> in;
    while(true){ int r=-1; for(int d=0;d<=D-1;d++) if(!wl[d].empty()){ r=wl[d].front(); wl[d].pop_front(); break; } if(r<0) break;
      done[r]=1;
      for(int j=0;j<NV;j++){ in.clear();
        const Row&R=rows[r];
        for(size_t i=0;i<R.c.size();i++){ u128 nm; if(!mulvar(mono[R.c[i]],j,nm)) continue; in.push_back({pos.at(nm),R.v[i]}); }
        if(in.empty()) continue;
        if(inSpanTest(in)){ nTestZero++; continue; }
        int ls=reduce_insert(in); if(ls<0){ nFalse++; if(++falseSince>=FALSE_TRIG) recompute(); } else nNew++; if(ls>=0){ done.push_back(0); if(ls<=D-1) wl[ls].push_back(rows.size()-1); }
        if(pivot[0]>=0) break; }
      if(pivot[0]>=0) break;
      if(el()>maxsec){ aborted=true; break; }
      if(D>=2 && D==DMAX && (long long)(mono.size()-rows.size())<=QMAX && (double)(mono.size()-rows.size()) <= SATR*mono.size() && (long long)mono.size()*((mono.size()-rows.size())/64+1)*(P==2?8:16) < MEMMAX){
        deque<vector<pair<uint32_t,uint8_t>>> Q; for(int d=0;d<=D-1;d++) for(int rr:wl[d]){ vector<pair<uint32_t,uint8_t>> u; for(size_t i=0;i<rows[rr].c.size();i++) u.push_back({rows[rr].c[i],rows[rr].v[i]}); Q.push_back(u); }
        bool ref=false; try{ ref=denseClosure(D,Q,maxsec,el); } catch(...) { aborted=true; break; }
        if(ref){ pivot[0]=0; denseRef=true; break; }
        denseToRows(D,done); for(int d=0;d<=8;d++) wl[d].clear(); usedDense=true; break; }
      static double lastp=0; if(getenv("PROG") && el()-lastp>10){ lastp=el(); long long tot=0; for(auto&rw:rows) tot+=rw.c.size(); size_t q=0; for(int d=0;d<=D-1;d++) q+=wl[d].size();
        fprintf(stderr,"    t=%.0f rows=%zu nnz=%lld queue=%zu filter-zero=%lld exact-zero=%lld new=%lld\n",el(),rows.size(),tot,q,nTestZero,nFalse,nNew); } }
    if(denseRef || pivot[0]>=0){ refutedAt=D; break; }
    if(aborted){ printf("ABORT at D=%d faces=%zu rows=%zu time=%.1f\n",D,mono.size(),rows.size(),el()); break; }
    vector<long long> piv(D+1,0); for(auto&rw:rows) piv[msz[rw.c[0]]]++; lastD=D; lastH=piv;
    long long tot=0; for(auto&rw:rows) tot+=rw.c.size();
    fprintf(stderr,"  D=%d not refuted: faces=%zu rows=%zu nnz=%lld time=%.1f  [filter-zero=%lld exact-zero=%lld new=%lld recomputes=%lld]\n",D,mono.size(),rows.size(),tot,el(),nTestZero,nFalse,nNew,nRecomp);
  }
  if(usedDense) fprintf(stderr,"  dense stats: new=%lld low=%lld zero=%lld\n",nDenseNew,nDenseLow,nDenseZero);
  printf("RESULT p=%d D=%s lastD=%d time=%.2f cols=%zu rows=%zu\n",P, refutedAt>0? to_string(refutedAt).c_str() : (aborted? "abort":">Dmax"), lastD, el(), mono.size(), rows.size());
  if(lastD>0){ printf("PIVOTS_BY_SIZE"); for(auto x:lastH) printf(" %lld",x); printf("\n"); }
  printf("FACES_BY_SIZE"); for(size_t k=0;k<blockStart.size();k++) printf(" %llu",(unsigned long long)((k+1<blockStart.size()? blockStart[k+1]:mono.size())-blockStart[k])); printf("\n");
}
