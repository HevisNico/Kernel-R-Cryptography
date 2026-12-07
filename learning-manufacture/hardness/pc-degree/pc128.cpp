// Degree-bounded Polynomial Calculus / Nullstellensatz refutation test over GF(p),
// in the multilinear ring F[x1..xn]/(x_i^2 - x_i).
//
// stdin:  p n d maxcols chunk
//         k   (number of axioms)
//         for each axiom: t  then t pairs "coef mask"   (mask = uint64 bitset of monomial)
// stdout: one line  key=value ...
//
// Method.  Columns = multilinear monomials of degree <= d, ordered by DEGREE DESCENDING
// (constant monomial is the last column).  With this order the leading (pivot) column of a
// row is a top-degree monomial, so in an RREF basis of a space V the rows whose pivot has
// degree <= d-1 form a basis of V ∩ P_{<=d-1}.
//   NS_d : V0 = span{ m * f : f axiom, m monomial, deg m + deg f <= d } (multilinearised).
//   PC_d : smallest V ⊇ V0 with x_i * (V ∩ P_{<=d-1}) ⊆ V for all i.  (Linear-algebra
//          characterisation of degree-d PC with Boolean axioms: lines of degree <= d,
//          multiplication by a variable only applied to lines of degree <= d-1.)
// Refuted iff the constant 1 ∈ V  iff  the last column is a pivot.
// Only new low-degree basis rows (pivot not among previously multiplied pivots) are multiplied
// in each round; this is a valid complement basis since leading-term sets are monotone.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <string>
extern "C" {
#include <m4ri/m4ri.h>
}
#include <flint/nmod_mat.h>
using namespace std;
typedef unsigned __int128 u64;
static inline int pc128(u64 x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
struct H{size_t operator()(u64 x)const{uint64_t a=(uint64_t)x,b=(uint64_t)(x>>64);return a*0x9E3779B97F4A7C15ULL ^ (b+0x632BE59BD9B4E019ULL+(a<<6)+(a>>2));}};

static int P, n, D; static long maxcols, CH;
static vector<u64> colmask; static unordered_map<u64,int,H> colidx; static int N, lowstart;
static size_t maxrows_seen = 0; static long echelons = 0;

struct SRow { vector<int> c; vector<unsigned> v; };

// temporary accumulator
static vector<unsigned> acc; static vector<int> touched; static vector<char> mark;
static inline void addterm(int col, unsigned val){
  if(!mark[col]){ mark[col]=1; touched.push_back(col); acc[col]=0; }
  acc[col] = (acc[col] + val) % P;
}
static SRow flush(){
  SRow r; for(int c: touched){ if(acc[c]%P){ r.c.push_back(c); r.v.push_back(acc[c]%P);} mark[c]=0; }
  touched.clear(); return r;
}

// ---------------- backends ----------------
struct GF2B {
  mzd_t* E; long cap; long r=0;
  void init(){ cap = N + CH; E = mzd_init(cap, N); }
  void put(long i, const SRow& s){ mzd_row_clear_offset(E,i,0); word* w=mzd_row(E,i);
    for(int c: s.c) w[c>>6] ^= ((word)1)<<(c&63); }
  void echelon(long rows){ mzd_t* W = mzd_init_window(E,0,0,rows,N); r = mzd_echelonize(W,1); mzd_free_window(W);
    echelons++; if((size_t)rows>maxrows_seen) maxrows_seen=rows; }
  int pivot(long i){ word* w=mzd_row(E,i); for(int k=0;k<E->width;k++) if(w[k]) return k*64+__builtin_ctzll(w[k]); return -1; }
  void getrow(long i, vector<pair<int,unsigned>>& out){ out.clear(); word* w=mzd_row(E,i);
    for(int k=0;k<E->width;k++){ word x=w[k]; while(x){ int b=__builtin_ctzll(x); x&=x-1; int c=k*64+b; if(c<N) out.push_back({c,1}); } } }
};
struct GFpB {
  nmod_mat_t E; long cap; long r=0;
  void init(){ cap = N + CH; nmod_mat_init(E, cap, N, P); }
  void put(long i, const SRow& s){ for(int j=0;j<N;j++) nmod_mat_entry(E,i,j)=0;
    for(size_t k=0;k<s.c.size();k++) nmod_mat_entry(E,i,s.c[k])=s.v[k]; }
  void echelon(long rows){ nmod_mat_t W; nmod_mat_window_init(W,E,0,0,rows,N); r = nmod_mat_rref(W);
    // rref permutes the window's row-pointer array only: propagate the permutation to E
    for(long i=0;i<rows;i++) E->rows[i]=W->rows[i];
    nmod_mat_window_clear(W);
    echelons++; if((size_t)rows>maxrows_seen) maxrows_seen=rows; }
  int pivot(long i){ for(int j=0;j<N;j++) if(nmod_mat_entry(E,i,j)) return j; return -1; }
  void getrow(long i, vector<pair<int,unsigned>>& out){ out.clear(); for(int j=0;j<N;j++){ auto x=nmod_mat_entry(E,i,j); if(x) out.push_back({j,(unsigned)x}); } }
};

template<class B> struct Solver {
  B b; vector<SRow> pend; bool refuted=false;
  void flushpend(){ if(pend.empty()) return; long i=b.r; for(auto& s: pend) b.put(i++, s); pend.clear();
    b.echelon(i); if(b.r>0 && b.pivot(b.r-1)==N-1) refuted=true; }
  void push(SRow&& s){ if(s.c.empty()) return; pend.push_back(std::move(s)); if((long)pend.size()>=CH) flushpend(); }
};

template<class B> int run(vector<vector<pair<unsigned,u64>>>& ax, int mode_ns_only){
  auto t0 = chrono::steady_clock::now();
  Solver<B> S; S.b.init();
  // ---- Macaulay stage (NS_d) ----
  vector<vector<u64>> monsByDeg(D+1);
  for(int c=0;c<N;c++) monsByDeg[pc128(colmask[c])].push_back(colmask[c]);
  long macrows=0;
  for(auto& f: ax){ int e=0; for(auto& t: f) e=max(e,pc128(t.second)); if(e>D) continue;
    for(int dm=0; dm<=D-e && !S.refuted; dm++) for(u64 m: monsByDeg[dm]){
      for(auto& t: f) addterm(colidx[m|t.second], t.first);
      S.push(flush()); macrows++; if(S.refuted) break; }
    if(S.refuted) break; }
  S.flushpend();
  bool ns = S.refuted; long rank_ns = S.b.r;
  int rounds=0;
  if(!ns && !mode_ns_only){
    vector<char> multiplied(N,0); vector<pair<int,unsigned>> row;
    while(!S.refuted){
      rounds++;
      // collect new low rows
      vector<long> todo;
      for(long i=0;i<S.b.r;i++){ int pv=S.b.pivot(i); if(pv>=lowstart && !multiplied[pv]){ todo.push_back(i);} }
      if(todo.empty()) break;
      // extract rows first (matrix will be overwritten by later echelons)
      vector<vector<pair<int,unsigned>>> rows; for(long i: todo){ S.b.getrow(i,row); rows.push_back(row); multiplied[row[0].first]=1; }
      for(auto& g: rows){ for(int v=0; v<n && !S.refuted; v++){ u64 bit=((u64)1)<<v;
          for(auto& t: g) addterm(colidx[colmask[t.first]|bit], t.second);
          S.push(flush()); }
        if(S.refuted) break; }
      S.flushpend();
    }
  }
  // pivots by degree (dimension of V ∩ P_{=k} leading terms), reported as pivdeg=c0,c1,...,cD
  vector<long> pd(D+1,0); if(!S.refuted) for(long i=0;i<S.b.r;i++){ int pv=S.b.pivot(i); if(pv>=0) pd[pc128(colmask[pv])]++; }
  string pds; for(int k=0;k<=D;k++){ pds += to_string(pd[k]); if(k<D) pds += ","; }
  double secs = chrono::duration<double>(chrono::steady_clock::now()-t0).count();
  printf("ns=%d pc=%d N=%d rank_ns=%ld rank=%ld macrows=%ld rounds=%d maxrows=%zu echelons=%ld secs=%.2f pivdeg=%s\n",
         ns?1:0, (ns||S.refuted)?1:0, N, rank_ns, S.b.r, macrows, rounds, maxrows_seen, echelons, secs, pds.c_str());
  return 0;
}

int main(int argc, char** argv){
  int ns_only = (argc>1 && !strcmp(argv[1],"ns"));
  if(scanf("%d %d %d %ld %ld",&P,&n,&D,&maxcols,&CH)!=5) return 1;
  int k; scanf("%d",&k); vector<vector<pair<unsigned,u64>>> ax(k);
  for(int i=0;i<k;i++){ int t; scanf("%d",&t); for(int j=0;j<t;j++){ unsigned c; int kk; scanf("%u %d",&c,&kk); u64 m=0; for(int q=0;q<kk;q++){int v; scanf("%d",&v); m|=((u64)1)<<v;} ax[i].push_back({c%(unsigned)P,m}); } }
  if(n>125){ printf("skip n>62 unsupported\n"); return 0; }
  // columns: degree descending
  for(int deg=D; deg>=0; deg--){
    if(deg==D-1) lowstart = colmask.size();
    // enumerate masks with popcount deg over n bits (Gosper)
    if(deg==0){ colmask.push_back(0); continue; }
    if(deg>n) continue;
    u64 m=(((u64)1)<<deg)-1, lim=((u64)1)<<n;
    while(m<lim){ colmask.push_back(m); u64 c=m&-m, r=m+c; m=(((r^m)>>2)/c)|r; }
  }
  if(D==0) lowstart=1;
  N = colmask.size();
  if(N>maxcols){ printf("skip N=%d\n",N); return 0; }
  colidx.reserve(N*2); for(int i=0;i<N;i++) colidx[colmask[i]]=i;
  acc.assign(N,0); mark.assign(N,0);
  if(CH<=0) CH = max(1024, N);
  if(P==2 && !getenv("FORCE_FLINT")) return run<GF2B>(ax, ns_only); else return run<GFpB>(ax, ns_only);
}
