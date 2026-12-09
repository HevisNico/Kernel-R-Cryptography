// Width-bounded resolution saturation with forward + lazy backward subsumption, up to 64*W variables.
// Input: m nclauses w0 wmax cap, then clauses (0-terminated DIMACS literals). Output per width: REFUTED/SATURATED/CAPPED.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#define W 4
typedef uint64_t u64;
#define HB 25
#define HS (1ul<<HB)
static u64 *CP, *CN; static int *CW; static long N, CAP; static long *PA, *PB;
static long *ht;                       // hash table of clause indices (-1 empty)
static u64 hsh(const u64 *p, const u64 *n){ u64 x=0x12345; for(int i=0;i<W;i++){ x^=p[i]*0x9E3779B97F4A7C15ULL; x=(x<<27)|(x>>37); x^=n[i]*0xC2B2AE3D27D4EB4FULL; x=(x<<31)|(x>>33);} x^=x>>29; x*=0xBF58476D1CE4E5B9ULL; x^=x>>32; return x&(HS-1);}
static int eq(long j, const u64 *p, const u64 *n){ for(int i=0;i<W;i++) if(CP[j*W+i]!=p[i]||CN[j*W+i]!=n[i]) return 0; return 1;}
static int hfind(const u64 *p, const u64 *n){ u64 h=hsh(p,n); while(ht[h]>=0){ if(eq(ht[h],p,n)) return 1; h=(h+1)&(HS-1);} return 0;}
static void hins(long j){ u64 h=hsh(CP+j*W,CN+j*W); while(ht[h]>=0){ if(eq(ht[h],CP+j*W,CN+j*W)) return; h=(h+1)&(HS-1);} ht[h]=j;}
static int lits[64];
static int getlits(const u64 *p, const u64 *n){ int k=0; for(int i=0;i<W;i++){ u64 a=p[i]; while(a){ int b=__builtin_ctzll(a); lits[k++]=i*64+b; a&=a-1;} a=n[i]; while(a){ int b=__builtin_ctzll(a); lits[k++]=64*W+i*64+b; a&=a-1;} } return k;}
static int subs(const u64 *p, const u64 *n, int proper){ int k=getlits(p,n); u64 lim=(1ULL<<k)-(proper?1:0);
  for(u64 s=0;s<lim;s++){ u64 sp[W]={0}, sn[W]={0}; for(int i=0;i<k;i++) if(s>>i&1){ int l=lits[i]; if(l<64*W) sp[l/64]|=1ULL<<(l%64); else { l-=64*W; sn[l/64]|=1ULL<<(l%64);} } if(hfind(sp,sn)) return 1; }
  return 0;}
static long *occ[128*W]; static long nocc[128*W], capo[128*W];
static void addocc(int l, long j){ if(nocc[l]==capo[l]){ capo[l]=capo[l]*2+16; occ[l]=realloc(occ[l],capo[l]*sizeof(long)); } occ[l][nocc[l]++]=j; }
static void activate(long j){ int k=getlits(CP+j*W,CN+j*W); int L[64]; memcpy(L,lits,k*sizeof(int)); for(int i=0;i<k;i++) addocc(L[i], j); }
int main(){
  int m,nc,w0,wmax; if(scanf("%d %d %d %d %ld",&m,&nc,&w0,&wmax,&CAP)!=5) return 1;
  if(m>64*W){ printf("too many variables\n"); return 1; }
  u64 *ip=calloc((size_t)nc*W,8), *in=calloc((size_t)nc*W,8);
  for(int i=0;i<nc;i++){ int x; while(scanf("%d",&x)==1&&x){ int v=abs(x)-1; if(x>0) ip[i*W+v/64]|=1ULL<<(v%64); else in[i*W+v/64]|=1ULL<<(v%64);} }
  ht=malloc(HS*sizeof(long)); CP=malloc((size_t)CAP*W*8); CN=malloc((size_t)CAP*W*8); CW=malloc(CAP*sizeof(int)); PA=malloc(CAP*sizeof(long)); PB=malloc(CAP*sizeof(long));
  char *done=malloc(CAP); long *act=malloc(CAP*sizeof(long));
  for(int w=w0; w<=wmax; w++){
    memset(ht,0xff,HS*sizeof(long)); N=0; memset(done,0,CAP);
    for(int i=0;i<nc;i++){ if(subs(ip+i*W,in+i*W,0)) continue; memcpy(CP+N*W,ip+i*W,W*8); memcpy(CN+N*W,in+i*W,W*8); CW[N]=getlits(ip+i*W,in+i*W); PA[N]=PB[N]=-1; hins(N); N++; }
    for(int l=0;l<128*W;l++) nocc[l]=0;
    long nact=0; int found=0, capped=0; long fa=-1, fb=-1;
    while(!found && !capped){
      for(int l=0;l<128*W;l++) nocc[l]=0;
      { long na=0; for(long a=0;a<nact;a++){ long j=act[a]; if(subs(CP+j*W,CN+j*W,1)) continue; act[na++]=j; activate(j);} nact=na; }
      int bw=999; for(long i=0;i<N;i++) if(!done[i] && CW[i]<bw){ bw=CW[i]; if(bw<=1) break; }
      if(bw==999) break;
      int shorter=0;
      for(long g=0; g<N && !found && !capped && !shorter; g++){
        if(done[g]||CW[g]!=bw) continue; done[g]=1;
        if(subs(CP+g*W,CN+g*W,1)) continue;
        u64 gp[W], gn[W]; memcpy(gp,CP+g*W,W*8); memcpy(gn,CN+g*W,W*8);
        int k=getlits(gp,gn); int L[64]; memcpy(L,lits,k*sizeof(int));
        for(int li=0; li<k && !found && !capped; li++){
          int l=L[li]; int ol = l<64*W ? l+64*W : l-64*W; long no=nocc[ol];
          for(long a=0;a<no;a++){ long j=occ[ol][a]; int cl=0; u64 rp[W], rn[W]; int rw=0;
            for(int i=0;i<W;i++){ u64 c1=(gp[i]&CN[j*W+i])|(gn[i]&CP[j*W+i]); cl+=__builtin_popcountll(c1); rp[i]=(gp[i]|CP[j*W+i])&~c1; rn[i]=(gn[i]|CN[j*W+i])&~c1; rw+=__builtin_popcountll(rp[i])+__builtin_popcountll(rn[i]); }
            if(cl!=1 || rw>w) continue;
            if(rw==0){ found=1; fa=g; fb=j; break; }
            if(subs(rp,rn,0)) continue;
            if(N>=CAP){ capped=1; break; }
            memcpy(CP+N*W,rp,W*8); memcpy(CN+N*W,rn,W*8); CW[N]=rw; PA[N]=g; PB[N]=j; hins(N); N++; if(rw<bw) shorter=1; }
        }
        act[nact++]=g; activate(g);
      }
    }
    printf("w=%d clauses=%ld %s\n", w, N, found?"REFUTED":(capped?"CAPPED":"SATURATED")); fflush(stdout);
    if(found){ char *mk=calloc(N,1); long *st=malloc(N*sizeof(long)); long sp=0, size=1, ninit=0; st[sp++]=fa; st[sp++]=fb;
      while(sp){ long x=st[--sp]; if(mk[x]) continue; mk[x]=1; size++; if(PA[x]<0){ ninit++; continue;} st[sp++]=PA[x]; st[sp++]=PB[x]; }
      printf("proof_size=%ld (derived %ld, initial %ld)\n", size, size-ninit, ninit); return 0; }
  }
  return 0;}
