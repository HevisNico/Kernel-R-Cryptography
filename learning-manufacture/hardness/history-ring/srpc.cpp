// Exact F_p polynomial calculus in the Stanley-Reisner ring of a flag (conflict) complex.
// Monomials = sets of pairwise non-conflicting variables (faces). x_j*M = M if j in M, 0 if j conflicts
// with M, else M+{j}. Degree-D closure C_D: smallest space containing the axioms (deg<=D) and closed under
// multiplication by variables of its elements of degree <= D-1. Echelon form w.r.t. a graded order, so
// C_D \cap V_{D-1} is spanned by the pivot rows with lead size <= D-1 (these are the rows we multiply).
// Incremental in D (C_{D-1} \subseteq C_D). Output: least D with 1 in C_D, and the Hilbert function
// H(k) = dim V_k - dim(C_d \cap V_k) of the last non-refuting closure C_d (V_k counted exactly).
// Input (stdin): nv nconf nax / conflict pairs / axioms: nterms {coef k v1..vk}.
// Usage: srpc p Dmax [maxcols] [maxsec]
#include <bits/stdc++.h>
using namespace std;
typedef unsigned __int128 u128;
static int P, NV, DMAX; static vector<vector<uint64_t>> adj; static int AW;
struct H128 { size_t operator()(const u128&x) const { uint64_t a=(uint64_t)x,b=(uint64_t)(x>>64); return a*0x9E3779B97F4A7C15ULL ^ (b+0x632BE59BD9B4E019ULL+(a<<6)+(a>>2)); } };
// monomial: up to 8 var ids (1-based, 16 bits each), sorted ascending, packed low slots first
static inline int msize(u128 m){int s=0; while(s<8 && ((m>>(16*s))&0xffff)) s++; return s;}
static inline int mvar(u128 m,int i){return (int)((m>>(16*i))&0xffff)-1;}
static unordered_map<u128,uint32_t,H128> colid; static vector<u128> colmono; static vector<uint8_t> colsz;
static uint32_t getcol(u128 m){ auto it=colid.find(m); if(it!=colid.end()) return it->second; uint32_t id=colmono.size(); colid.emplace(m,id); colmono.push_back(m); colsz.push_back(msize(m)); return id; }
static inline bool conf(int a,int b){return (adj[a][b>>6]>>(b&63))&1;}
// returns false if product is zero
static bool mulvar(u128 m,int j,u128&out){ int s=msize(m); int v[8]; for(int i=0;i<s;i++){v[i]=mvar(m,i); if(v[i]==j){out=m;return true;} if(conf(v[i],j)) return false;}
  if(s>=8) {fprintf(stderr,"deg>8\n"); exit(1);} int w[9],k=0; bool ins=false; for(int i=0;i<s;i++){ if(!ins && j<v[i]){w[k++]=j;ins=true;} w[k++]=v[i]; } if(!ins) w[k++]=j;
  u128 r=0; for(int i=0;i<k;i++) r|=((u128)(w[i]+1))<<(16*i); out=r; return true; }
static inline uint64_t rankof(uint32_t c){ return ((uint64_t)colsz[c]<<40)|c; } // graded order, ties by id
struct Row { vector<uint32_t> c; vector<uint8_t> v; }; // sorted by rank descending, c[0]=lead
static vector<Row> rows; static vector<int> pivot; // pivot[col] -> row index or -1
static vector<uint8_t> acc; static vector<uint8_t> inh; static int INV[256];
static long long nred=0; static bool LEADONLY=getenv("FULLRED")==nullptr;
// reduce an input row (given as col->coef pairs) fully against pivots; insert if nonzero. returns lead size or -1
static int reduce_insert(vector<pair<uint32_t,uint8_t>>& in){
  size_t nc=colmono.size(); if(acc.size()<nc){acc.resize(nc*2+16,0); inh.resize(nc*2+16,0);} if(pivot.size()<nc) pivot.resize(nc*2+16,-1);
  priority_queue<uint64_t> hp; for(auto&t:in){ uint32_t c=t.first; acc[c]=(acc[c]+t.second)%P; if(!inh[c]){inh[c]=1; hp.push(rankof(c));} }
  Row out; nred++;
  while(!hp.empty()){ uint32_t c=(uint32_t)(hp.top()&((1ULL<<40)-1)); hp.pop(); inh[c]=0; uint8_t a=acc[c]; if(!a) continue; acc[c]=0;
    int pr = c<pivot.size()? pivot[c] : -1;
    if(pr>=0){ Row&b=rows[pr]; uint8_t f=(uint8_t)(a*INV[b.v[0]]%P); // subtract f*b (b.v[0] lead coef), lead cancels
      for(size_t i=1;i<b.c.size();i++){ uint32_t cc=b.c[i]; acc[cc]=(uint8_t)((acc[cc]+(P-f)*b.v[i])%P); if(!inh[cc]){inh[cc]=1; hp.push(rankof(cc));} } }
    else { out.c.push_back(c); out.v.push_back(a); if(LEADONLY && out.c.size()==1){ while(!hp.empty()){ uint32_t c2=(uint32_t)(hp.top()&((1ULL<<40)-1)); hp.pop(); inh[c2]=0; if(acc[c2]){ out.c.push_back(c2); out.v.push_back(acc[c2]); acc[c2]=0; } } } }
  }
  if(out.c.empty()) return -1;
  // normalize lead coef to 1
  uint8_t il=INV[out.v[0]]; for(auto&x:out.v) x=(uint8_t)(x*il%P);
  pivot[out.c[0]]=rows.size(); rows.push_back(move(out)); return colsz[rows.back().c[0]];
}
int main(int argc,char**argv){
  P=atoi(argv[1]); DMAX=atoi(argv[2]); long long maxcols = argc>3? atoll(argv[3]) : 40000000LL; double maxsec = argc>4? atof(argv[4]) : 1e9;
  for(int a=1;a<P;a++) for(int b=1;b<P;b++) if(a*b%P==1) INV[a]=b;
  int nconf,nax; if(scanf("%d %d %d",&NV,&nconf,&nax)!=3) return 1; AW=(NV+63)/64; adj.assign(NV,vector<uint64_t>(AW,0));
  for(int i=0;i<nconf;i++){int a,b; if(scanf("%d %d",&a,&b)!=2) return 1; adj[a][b>>6]|=1ULL<<(b&63); adj[b][a>>6]|=1ULL<<(a&63);}
  vector<vector<pair<u128,int>>> ax(nax); int axdeg=0;
  for(int i=0;i<nax;i++){int nt; if(scanf("%d",&nt)!=1) return 1; for(int t=0;t<nt;t++){int cf,k; if(scanf("%d %d",&cf,&k)!=2) return 1; vector<int> vs(k); for(auto&x:vs) if(scanf("%d",&x)!=1) return 1; sort(vs.begin(),vs.end()); vs.erase(unique(vs.begin(),vs.end()),vs.end());
      bool zero=false; for(size_t a=0;a<vs.size();a++) for(size_t b=a+1;b<vs.size();b++) if(conf(vs[a],vs[b])) zero=true; if(zero) continue;
      u128 m=0; for(size_t q=0;q<vs.size();q++) m|=((u128)(vs[q]+1))<<(16*q); ax[i].push_back({m,((cf%P)+P)%P}); axdeg=max(axdeg,(int)vs.size()); } }
  getcol(0); // constant monomial is column 0
  auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  int refutedAt=-1; int lastD=0; vector<long long> lastH;
  size_t processedUpTo=0; // rows are multiplied once their lead size <= D-1; track which (row,degree) done
  vector<char> done; // done[r]=1 if row r already multiplied by all variables
  bool aborted=false;
  for(int D=1; D<=DMAX; D++){
    // insert axioms of degree <= D (once)
    for(int i=0;i<nax;i++){ int dg=0; for(auto&t:ax[i]) dg=max(dg,msize(t.first)); if(dg!=D && !(D==1 && dg==0)) continue;
      vector<pair<uint32_t,uint8_t>> in; for(auto&t:ax[i]) if(t.second) in.push_back({getcol(t.first),(uint8_t)t.second}); reduce_insert(in); }
    if(pivot.size()>0 && pivot[0]>=0){ refutedAt=D; break; }
    // closure: worklist of rows with lead size <= D-1 not yet multiplied
    deque<int> wl[9]; done.resize(rows.size(),0);
    for(size_t r=0;r<rows.size();r++) if(!done[r] && colsz[rows[r].c[0]]<=D-1) wl[colsz[rows[r].c[0]]].push_back(r);
    while(true){ int r=-1; for(int d=0;d<=D-1;d++) if(!wl[d].empty()){ r=wl[d].front(); wl[d].pop_front(); break; } if(r<0) break;
      done[r]=1;
      for(int j=0;j<NV;j++){ vector<pair<uint32_t,uint8_t>> in; in.reserve(rows[r].c.size());
        bool over=false;
        for(size_t i=0;i<rows[r].c.size();i++){ u128 nm; if(!mulvar(colmono[rows[r].c[i]],j,nm)) continue; uint32_t c=getcol(nm); if(colsz[c]>D) over=true; in.push_back({c,rows[r].v[i]}); }
        if(over || in.empty()) continue; // degree of product row: max over surviving monos (all <= D since row deg <= D-1)
        sort(in.begin(),in.end()); // merge duplicates
        vector<pair<uint32_t,uint8_t>> in2; for(auto&t:in){ if(!in2.empty() && in2.back().first==t.first) in2.back().second=(in2.back().second+t.second)%P; else in2.push_back(t);} 
        int ls=reduce_insert(in2); if(ls>=0){ done.push_back(0); if(ls<=D-1) wl[ls].push_back(rows.size()-1); }
        if(pivot[0]>=0) break;
      }
      if(pivot[0]>=0) break;
      if((long long)colmono.size()>maxcols || el()>maxsec){ aborted=true; break; }
    }
    if(pivot[0]>=0){ refutedAt=D; break; }
    if(aborted){ printf("ABORT at D=%d cols=%zu rows=%zu time=%.1f\n",D,colmono.size(),rows.size(),el()); break; }
    // Hilbert data of C_D: pivots per lead size
    vector<long long> piv(D+1,0); for(auto&rw:rows) piv[colsz[rw.c[0]]]++;
    lastD=D; lastH=piv;
    long long tot=0; for(auto&rw:rows) tot+=rw.c.size();
    fprintf(stderr,"  D=%d not refuted: cols=%zu rows=%zu nnz=%lld time=%.1f\n",D,colmono.size(),rows.size(),tot,el());
  }
  printf("RESULT p=%d D=%s lastD=%d time=%.2f cols=%zu rows=%zu\n",P, refutedAt>0? to_string(refutedAt).c_str() : (aborted? "abort":">Dmax"), lastD, el(), colmono.size(), rows.size());
  if(lastD>0){ printf("PIVOTS_BY_SIZE"); for(auto x:lastH) printf(" %lld",x); printf("\n"); }
}
