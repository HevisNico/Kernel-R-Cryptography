// Guess-and-determine with linear propagation for MAJ5∘XOR_r (a parity decision tree /
// tree-like Res(+) refutation).  Each output j has 5 linear forms l_{j,t} (block parities).
// Propagation to fixpoint, over the current affine system A (echelon form):
//   a = #forms determined = y_j, b = #determined != y_j:  b>=3 -> conflict; a>=3 -> satisfied;
//   b==2 -> every undetermined form := y_j (new linear equations).
// Branch on one undetermined form of an unsatisfied output (heuristic H), both values.
// stdin: n m r ; then m lines: y s_0..s_{5r-1}.  argv: H nodelimit
// stdout: answer nodes leaves
#include <bits/stdc++.h>
using namespace std;
const int W=8; // up to 512 vars
struct V{ uint64_t w[W]; bool c; };
int n,m,r,H; long long nodes=0,leaves=0,NL;
vector<array<V,5>> F; vector<int> Y;
struct Sys{ vector<V> rows; vector<int> piv; };
static inline int lead(const V&v){ for(int i=W-1;i>=0;i--) if(v.w[i]) return i*64+63-__builtin_clzll(v.w[i]); return -1; }
static inline bool bit(const V&v,int p){ return v.w[p>>6]>>(p&63)&1; }
static inline void xr(V&a,const V&b){ for(int i=0;i<W;i++) a.w[i]^=b.w[i]; a.c^=b.c; }
// reduce v by system; rows sorted so that each pivot appears only in its row (fully reduced)
static inline void red(const Sys&S,V&v){ for(size_t k=0;k<S.rows.size();k++) if(bit(v,S.piv[k])) xr(v,S.rows[k]); }
static inline bool zero(const V&v){ for(int i=0;i<W;i++) if(v.w[i]) return false; return true; }
// add equation v (v.c = rhs); returns false on inconsistency
bool add(Sys&S,V v){ red(S,v); int p=lead(v); if(p<0) return !v.c;
  for(size_t k=0;k<S.rows.size();k++) if(bit(S.rows[k],p)) xr(S.rows[k],v);
  S.rows.push_back(v); S.piv.push_back(p); return true; }
// returns 0 conflict, 1 all satisfied, 2 open; fills branch choice
int prop(Sys&S,V&choice){
  while(true){ bool changed=false; int best=-1; double bs=-1; bool allsat=true;
    for(int j=0;j<m;j++){ int a=0,b=0; int und[5],u=0; V rv[5];
      for(int t=0;t<5;t++){ V v=F[j][t]; red(S,v); if(zero(v)){ if((int)v.c==Y[j]) a++; else b++; } else { rv[t]=v; und[u++]=t; } }
      if(b>=3) return 0; if(a>=3) continue; allsat=false;
      if(b==2){ for(int k=0;k<u;k++){ V e=rv[und[k]]; e.c^= (bool)Y[j]; if(!add(S,e)) return 0; } changed=true; continue; }
      double sc = (H==0)? b*10+a : (H==1? b*10-a : b*10+a+ (double)rand()/RAND_MAX);
      if(sc>bs){ bs=sc; best=j; V e=rv[und[0]]; e.c=false; choice=e; }
    }
    if(!changed){ return allsat?1:2; }
  }
}
int dfs(Sys S){ nodes++; if(nodes>NL) return -1; V ch; int s=prop(S,ch);
  if(s==0){leaves++; return 0;} if(s==1) return 1;
  for(int val=0;val<2;val++){ Sys T=S; V e=ch; e.c=val; if(!add(T,e)){ nodes++; leaves++; continue; } int q=dfs(T); if(q!=0) return q; }
  return 0; }
int main(int argc,char**argv){ H=atoi(argv[1]); NL=atoll(argv[2]); srand(1);
  if(scanf("%d %d %d",&n,&m,&r)!=3) return 1; F.resize(m); Y.resize(m);
  for(int j=0;j<m;j++){ scanf("%d",&Y[j]); for(int t=0;t<5;t++){ memset(&F[j][t],0,sizeof(V)); }
    for(int k=0;k<5*r;k++){ int s; scanf("%d",&s); F[j][k/r].w[s>>6]|=1ull<<(s&63); } }
  Sys S; int a=dfs(S); printf("%s %lld %lld\n", a==1?"SAT":a==0?"UNSAT":"LIMIT", nodes, leaves); }
