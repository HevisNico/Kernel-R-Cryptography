/* Random-order cancellation Monte Carlo (hinge SGD lr 1, threshold 1, one epoch, w0 = 0).
   stdin: n k / then n lines: y s f1..fs / then ntargets t1.. 
   argv: T seed dumpcap dumpfile
   For each target e and each of T uniform permutations pi (xorshift128+, Fisher-Yates):
     outcome silent  : e does not update in replay(pi)
     outcome forged  : e updates and replay(pi) == replay(pi\e)   (checked by early stop at equality)
     outcome differs : otherwise
   Also block-grinding counts: for R in {10,100,1000}, number of consecutive blocks of R trials with >=1 forged.
   Output one line per target: e silent forged differs b10 nb10 b100 nb100 b1000 nb1000 meanpos_resync
   Dumps up to dumpcap forged permutations per target to dumpfile (e then pi). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static uint64_t s0, s1;
static inline uint64_t rnd(void){ uint64_t x=s0, y=s1; s0=y; x^=x<<23; s1=x^y^(x>>17)^(y>>26); return s1+y; }
static inline uint32_t rbelow(uint32_t m){ return (uint32_t)(((rnd()>>32) * (uint64_t)m) >> 32); }
int main(int argc, char**argv){
  long T = atol(argv[1]); uint64_t seed = strtoull(argv[2],0,10); int cap = atoi(argv[3]);
  FILE *df = fopen(argv[4], "w");
  int n,k; if(scanf("%d %d",&n,&k)!=2) return 1;
  int *Y = malloc(n*sizeof(int)), *S = malloc(n*sizeof(int)), (*F)[16] = malloc(n*sizeof(*F));
  for(int i=0;i<n;i++){ if(scanf("%d %d",&Y[i],&S[i])!=2) return 1; for(int j=0;j<S[i];j++) if(scanf("%d",&F[i][j])!=1) return 1; }
  int nt; if(scanf("%d",&nt)!=1) return 1; int *tg = malloc(nt*sizeof(int)); for(int i=0;i<nt;i++) if(scanf("%d",&tg[i])!=1) return 1;
  int *pi = malloc(n*sizeof(int)); int *w1 = malloc(k*sizeof(int)), *w2 = malloc(k*sizeof(int));
  s0 = seed*0x9E3779B97F4A7C15ULL + 1; s1 = seed ^ 0xD1B54A32D192ED03ULL; for(int i=0;i<20;i++) rnd();
  for(int t=0;t<nt;t++){
    int e = tg[t]; long sil=0, forg=0, dif=0; int dumped=0;
    long b10=0,nb10=0,b100=0,nb100=0,b1000=0,nb1000=0; int h10=0,h100=0,h1000=0; double resync=0;
    for(long tr=0; tr<T; tr++){
      for(int i=0;i<n;i++) pi[i]=i;
      for(int i=n-1;i>0;i--){ int j=rbelow(i+1); int x=pi[i]; pi[i]=pi[j]; pi[j]=x; }
      memset(w1,0,k*sizeof(int));
      int p=0, out=0;
      for(; p<n; p++){
        int i=pi[p]; int m=0; for(int j=0;j<S[i];j++) m+=w1[F[i][j]]; m*=Y[i];
        if(i==e){ if(m>=1){ out=0; } else out=1; break; }
        if(m<1) for(int j=0;j<S[i];j++) w1[F[i][j]]+=Y[i];
      }
      int ok=0;
      if(out==0) sil++;
      else {
        memcpy(w2,w1,k*sizeof(int));
        for(int j=0;j<S[e];j++) w1[F[e][j]]+=Y[e];
        int nd = 0; for(int j=0;j<S[e];j++) nd++;  /* features distinct within a row */
        int q=p+1;
        for(; q<n && nd>0; q++){
          int i=pi[q]; int m1=0,m2=0; for(int j=0;j<S[i];j++){ m1+=w1[F[i][j]]; m2+=w2[F[i][j]]; }
          m1*=Y[i]; m2*=Y[i];
          int u1=m1<1, u2=m2<1;
          if(u1||u2) for(int j=0;j<S[i];j++){ int f=F[i][j]; int before = (w1[f]!=w2[f]);
              if(u1) w1[f]+=Y[i]; if(u2) w2[f]+=Y[i]; int after=(w1[f]!=w2[f]); nd += after-before; }
        }
        if(nd==0){ forg++; ok=1; resync += q-p; if(dumped<cap){ fprintf(df,"%d",e); for(int i=0;i<n;i++) fprintf(df," %d",pi[i]); fprintf(df,"\n"); dumped++; } }
        else dif++;
      }
      h10|=ok; h100|=ok; h1000|=ok;
      if((tr+1)%10==0){ b10+=h10; nb10++; h10=0; }
      if((tr+1)%100==0){ b100+=h100; nb100++; h100=0; }
      if((tr+1)%1000==0){ b1000+=h1000; nb1000++; h1000=0; }
    }
    printf("%d %ld %ld %ld %ld %ld %ld %ld %ld %ld %.2f\n", e, sil, forg, dif, b10,nb10,b100,nb100,b1000,nb1000, forg? resync/forg:0.0);
    fflush(stdout);
  }
  fclose(df); return 0;
}
