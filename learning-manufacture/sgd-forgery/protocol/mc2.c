/* Multi-order random-order cancellation Monte Carlo (hinge SGD lr 1, threshold 1, w0 = 0).
   stdin as mc.c.  argv: T seed dumpcap dumpfile E mode
   mode 0 (seq)  : E epochs, epoch j uses its own uniform permutation pi_j of all rows; run 1 = all rows,
                   run 2 = same permutations with e removed; weights carried across epochs.
                   silent = e never updates in run 1; forged = e updated >=1 time and final w1 == w2.
   mode 1 (indep): E independent single-epoch audits, each from w = 0 with its own pi_j;
                   forged = every audit ends with w1 == w2 AND e updated in at least one audit;
                   silent = e silent in every audit.
   Output per target: e silent forged differs b10 nb10 b100 nb100 b1000 nb1000 0
   Dump per forged trial: "e E pi_1 ... pi_E" (E*n ints). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static uint64_t s0, s1;
static inline uint64_t rnd(void){ uint64_t x=s0, y=s1; s0=y; x^=x<<23; s1=x^y^(x>>17)^(y>>26); return s1+y; }
static inline uint32_t rbelow(uint32_t m){ return (uint32_t)(((rnd()>>32) * (uint64_t)m) >> 32); }
int n,k,*Y,*S,(*F)[16];
static inline int marg(int*w,int i){ int m=0; for(int j=0;j<S[i];j++) m+=w[F[i][j]]; return m*Y[i]; }
static inline void add(int*w,int i){ for(int j=0;j<S[i];j++) w[F[i][j]]+=Y[i]; }
int main(int argc, char**argv){
  long T = atol(argv[1]); uint64_t seed = strtoull(argv[2],0,10); int cap = atoi(argv[3]);
  FILE *df = fopen(argv[4], "w"); int E = atoi(argv[5]); int mode = atoi(argv[6]);
  if(scanf("%d %d",&n,&k)!=2) return 1;
  Y = malloc(n*sizeof(int)); S = malloc(n*sizeof(int)); F = malloc(n*sizeof(*F));
  for(int i=0;i<n;i++){ if(scanf("%d %d",&Y[i],&S[i])!=2) return 1; for(int j=0;j<S[i];j++) if(scanf("%d",&F[i][j])!=1) return 1; }
  int nt; if(scanf("%d",&nt)!=1) return 1; int *tg = malloc(nt*sizeof(int)); for(int i=0;i<nt;i++) if(scanf("%d",&tg[i])!=1) return 1;
  int *pi = malloc((size_t)E*n*sizeof(int)); int *w1 = malloc(k*sizeof(int)), *w2 = malloc(k*sizeof(int));
  s0 = seed*0x9E3779B97F4A7C15ULL + 1; s1 = seed ^ 0xD1B54A32D192ED03ULL; for(int i=0;i<20;i++) rnd();
  for(int t=0;t<nt;t++){
    int e = tg[t]; long sil=0, forg=0, dif=0; int dumped=0;
    long b10=0,nb10=0,b100=0,nb100=0,b1000=0,nb1000=0; int h10=0,h100=0,h1000=0;
    for(long tr=0; tr<T; tr++){
      for(int ep=0; ep<E; ep++){ int *P=pi+ep*n; for(int i=0;i<n;i++) P[i]=i;
        for(int i=n-1;i>0;i--){ int j=rbelow(i+1); int x=P[i]; P[i]=P[j]; P[j]=x; } }
      int everup=0, allmatch=1;
      memset(w1,0,k*sizeof(int)); memset(w2,0,k*sizeof(int));
      for(int ep=0; ep<E; ep++){
        int *P=pi+ep*n;
        if(mode==1){ memset(w1,0,k*sizeof(int)); memset(w2,0,k*sizeof(int)); }
        for(int p=0;p<n;p++){
          int i=P[p];
          int m1=marg(w1,i);
          if(i==e){ if(m1<1){ add(w1,i); everup=1; } continue; }
          int m2=marg(w2,i);
          if(m1<1) add(w1,i); if(m2<1) add(w2,i);
        }
        if(mode==1){ if(memcmp(w1,w2,k*sizeof(int))) allmatch=0; }
      }
      int eq = (mode==1) ? allmatch : !memcmp(w1,w2,k*sizeof(int));
      int ok=0;
      if(!everup) sil++;
      else if(eq){ forg++; ok=1; if(dumped<cap){ fprintf(df,"%d %d",e,E); for(int i=0;i<E*n;i++) fprintf(df," %d",pi[i]); fprintf(df,"\n"); dumped++; } }
      else dif++;
      h10|=ok; h100|=ok; h1000|=ok;
      if((tr+1)%10==0){ b10+=h10; nb10++; h10=0; }
      if((tr+1)%100==0){ b100+=h100; nb100++; h100=0; }
      if((tr+1)%1000==0){ b1000+=h1000; nb1000++; h1000=0; }
    }
    printf("%d %ld %ld %ld %ld %ld %ld %ld %ld %ld 0\n", e, sil, forg, dif, b10,nb10,b100,nb100,b1000,nb1000);
    fflush(stdout);
  }
  fclose(df); return 0;
}
