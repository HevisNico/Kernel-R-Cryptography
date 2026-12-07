/* Exact parity-decision-tree depth for the search problem "find a falsified constraint" of an
   UNSAT tau formula.  A node is an affine subspace V of F_2^n (stored as a bitmask over the 2^n
   points).  V is a leaf iff some constraint j is false on every point of V.  A query is a linear
   form l (not constant on V); children V&{l=0}, V&{l=1}.  depth(V) computed by iterative deepening
   with a memo (lower bounds).  Distinct queries on V = nonzero forms modulo the annihilator of V
   (forms constant on V); we keep one representative per coset (reduced w.r.t. an echelon basis).
   stdin: n m, then m lines "s0 s1 s2 s3 s4 y".  n <= 10. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXW 64
typedef struct { uint64_t w[MAXW]; } mask;
static int n, m, W, N;
static mask F[512];          /* points satisfying constraint j */
static mask *L;              /* points with l.x = 1 */
static long long nodes = 0;
static int varonly = 0; /* argv[1]=="var": ordinary decision tree (single-variable queries) */
/* memo: open addressing, key mask, value lb (depth >= lb proven) */
static unsigned HB = 24;
#define HS (1u<<HB)
static uint64_t *hk; static signed char *hv;
static uint64_t hsh(const mask *a){ uint64_t h=1469598103934665603ULL; for(int i=0;i<W;i++){h^=a->w[i]; h*=1099511628211ULL; h^=h>>29;} return h; }
static int eq(const mask*a,const mask*b){ for(int i=0;i<W;i++) if(a->w[i]!=b->w[i]) return 0; return 1; }
static int isz(const mask*a){ for(int i=0;i<W;i++) if(a->w[i]) return 0; return 1; }
static int getlb(const mask*a){ uint64_t h=hsh(a)&(HS-1); for(int p=0;p<64;p++){ uint64_t i=(h+p)&(HS-1); if(hv[i]<0) return 0; if(!memcmp(&hk[i*W],a->w,8*W)) return hv[i]; } return 0; }
static void setlb(const mask*a,int v){ uint64_t h=hsh(a)&(HS-1); for(int p=0;p<64;p++){ uint64_t i=(h+p)&(HS-1); if(hv[i]<0||!memcmp(&hk[i*W],a->w,8*W)){ memcpy(&hk[i*W],a->w,8*W); if(v>hv[i]) hv[i]=v; return;} } uint64_t i=h; memcpy(&hk[i*W],a->w,8*W); hv[i]=v; }
static int leaf(const mask*V){ for(int j=0;j<m;j++){ int z=1; for(int i=0;i<W;i++) if(V->w[i]&F[j].w[i]){z=0;break;} if(z) return 1; } return 0; }
static int feas(const mask *V, int d){
  nodes++;
  if (leaf(V)) return 1;
  if (d==0) return 0;
  if (getlb(V) > d) return 0;
  /* annihilator echelon basis */
  int piv[16]; int ab[16]; int na=0;
  mask V0,V1;
  int *cand = malloc(sizeof(int)*N); int nc=0;
  for (int l=1;l<N;l++){
    int any0=0, any1=0;
    for(int i=0;i<W;i++){ uint64_t a=V->w[i]&L[l].w[i], b=V->w[i]&~L[l].w[i]; if(a) any1=1; if(b) any0=1; }
    if (!(any0&&any1)) { /* constant on V: add to annihilator */
      int r=l; for(int k=0;k<na;k++) if((r>>piv[k])&1) r^=ab[k];
      if (r){ int p=31-__builtin_clz(r); for(int k=0;k<na;k++) if((ab[k]>>p)&1) ab[k]^=r; ab[na]=r; piv[na]=p; na++; }
    } else cand[nc++]=l;
  }
  for (int c=0;c<nc;c++){
    int l=cand[c], r=l; for(int k=0;k<na;k++) if((r>>piv[k])&1) r^=ab[k];
    if (r!=l) continue;   /* not coset representative */
    if (varonly && __builtin_popcount(l)!=1) continue;
    for(int i=0;i<W;i++){ V1.w[i]=V->w[i]&L[l].w[i]; V0.w[i]=V->w[i]&~L[l].w[i]; }
    if (feas(&V0,d-1) && feas(&V1,d-1)) { free(cand); return 1; }
  }
  free(cand);
  setlb(V,d+1);
  return 0;
}
int main(int argc,char**argv){
  if(argc>1 && !strcmp(argv[1],"var")) varonly=1;
  if(scanf("%d %d",&n,&m)!=2) return 1;
  N=1<<n; W=(N+63)/64; if(W<1) W=1; if(n>=11) HB=20; else if(n>=9) HB=22;
  for(int j=0;j<m;j++){ int s[5],y; scanf("%d %d %d %d %d %d",&s[0],&s[1],&s[2],&s[3],&s[4],&y);
    memset(&F[j],0,sizeof(mask));
    for(int x=0;x<N;x++){ int b=((x>>s[0])^(x>>s[1])^(x>>s[2])^((x>>s[3])&(x>>s[4])))&1; if(b==y) F[j].w[x>>6]|=1ULL<<(x&63); } }
  L=calloc(N,sizeof(mask));
  for(int l=0;l<N;l++) for(int x=0;x<N;x++) if(__builtin_parity(l&x)) L[l].w[x>>6]|=1ULL<<(x&63);
  /* SAT check */
  for(int x=0;x<N;x++){ int ok=1; for(int j=0;j<m;j++) if(!((F[j].w[x>>6]>>(x&63))&1)){ok=0;break;} if(ok){ printf("SAT\n"); return 0; } }
  hk=malloc(8*(size_t)W*HS); hv=malloc(HS); memset(hv,-1,HS);
  mask V; memset(&V,0,sizeof V); for(int x=0;x<N;x++) V.w[x>>6]|=1ULL<<(x&63);
  for(int d=0; d<=n; d++){ if(feas(&V,d)){ printf("UNSAT depth %d nodes %lld\n", d, nodes); return 0; } fprintf(stderr,"depth>%d nodes %lld\n",d,nodes); }
  return 0;
}
