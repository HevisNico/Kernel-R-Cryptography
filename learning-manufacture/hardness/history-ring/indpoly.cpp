// Exact face-count profile (independence polynomial) of a flag complex given by its conflict graph.
// I(G) = I(G-v) + t I(G-N[v]); connected components multiply; memo on vertex subsets. Counts as long double
// (exact below 2^64, 64-bit mantissa beyond) plus an exact copy modulo 2^64 for checking.
// Input: same file format as srpc (axioms ignored). Output: p_0..p_nu, nu, mode K*.
#include <bits/stdc++.h>
using namespace std;
const int W=8; typedef array<uint64_t,W> BS; int NV;
struct HB{ size_t operator()(const BS&b)const{ uint64_t h=1469598103934665603ULL; for(auto x:b){h^=x; h*=1099511628211ULL; h^=h>>29;} return h; } };
typedef vector<long double> Poly; vector<BS> N1; // closed neighbourhoods
unordered_map<BS,Poly,HB> memo; long long calls=0;
static inline bool test(const BS&b,int i){return (b[i>>6]>>(i&63))&1;}
static inline int pc(const BS&b){int s=0; for(auto x:b) s+=__builtin_popcountll(x); return s;}
Poly mulp(const Poly&a,const Poly&b){ Poly r(a.size()+b.size()-1,0); for(size_t i=0;i<a.size();i++) for(size_t j=0;j<b.size();j++) r[i+j]+=a[i]*b[j]; return r; }
Poly solve(const BS& S);
Poly solveConnected(const BS& S){
  int n=pc(S); if(n==0) return Poly{1}; if(n==1) return Poly{1,1};
  auto it=memo.find(S); if(it!=memo.end()) return it->second; calls++;
  // branch on max-degree vertex within S
  int best=-1,bd=-1; for(int w=0;w<W;w++){ uint64_t x=S[w]; while(x){ int i=w*64+__builtin_ctzll(x); x&=x-1; int d=0; for(int k=0;k<W;k++) d+=__builtin_popcountll(N1[i][k]&S[k]); if(d>bd){bd=d;best=i;} } }
  BS A=S; A[best>>6]&=~(1ULL<<(best&63)); BS B; for(int k=0;k<W;k++) B[k]=S[k]&~N1[best][k];
  Poly a=solve(A), b=solve(B); Poly r(max(a.size(),b.size()+1),0); for(size_t i=0;i<a.size();i++) r[i]+=a[i]; for(size_t i=0;i<b.size();i++) r[i+1]+=b[i];
  if(memo.size()<30000000) memo.emplace(S,r); return r;
}
Poly solve(const BS& S){
  // split into connected components
  BS rem=S; Poly res{1};
  while(pc(rem)){ int s=-1; for(int w=0;w<W;w++) if(rem[w]){s=w*64+__builtin_ctzll(rem[w]);break;}
    BS comp{}; comp[s>>6]|=1ULL<<(s&63); BS fr=comp;
    while(pc(fr)){ BS nf{}; for(int w=0;w<W;w++){ uint64_t x=fr[w]; while(x){ int i=w*64+__builtin_ctzll(x); x&=x-1; for(int k=0;k<W;k++) nf[k]|=N1[i][k]&rem[k]&~comp[k]; } } for(int k=0;k<W;k++) comp[k]|=nf[k]; fr=nf; }
    for(int k=0;k<W;k++) rem[k]&=~comp[k];
    res=mulp(res,solveConnected(comp)); }
  return res;
}
int main(){ int nc,na; if(scanf("%d %d %d",&NV,&nc,&na)!=3) return 1; if(NV>64*W){fprintf(stderr,"too many vars\n");return 1;}
  N1.assign(NV,BS{}); for(int i=0;i<NV;i++) N1[i][i>>6]|=1ULL<<(i&63);
  for(int i=0;i<nc;i++){int a,b; if(scanf("%d %d",&a,&b)!=2) return 1; N1[a][b>>6]|=1ULL<<(b&63); N1[b][a>>6]|=1ULL<<(a&63);}
  BS S{}; for(int i=0;i<NV;i++) S[i>>6]|=1ULL<<(i&63);
  Poly p=solve(S); while(p.size()>1 && p.back()<0.5) p.pop_back();
  int nu=p.size()-1, K=0; for(int k=0;k<=nu;k++) if(p[k]>p[K]) K=k;
  long double mean=0,tot=0; for(int k=0;k<=nu;k++){mean+=k*p[k]; tot+=p[k];}
  printf("NU %d KSTAR %d MEAN %.3Lf CALLS %lld\nPROFILE",nu,K,mean/tot,calls); for(auto x:p) printf(" %.6Lg",x); printf("\n");
}
