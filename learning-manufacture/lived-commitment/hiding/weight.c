/* Greedy-order probability of each exact cover P' of W.
   Pr_order[greedy outputs P'] = Pr[every non-P' lesson e appears after some P' lesson meeting it]
   = f(P'),  f(T) = sum_{x in T} f(T\x) / (|T| + a(T)),  f(empty)=1,
   T = P' lessons not yet seen, a(T) = #{non-P' lessons e : N(e) subset of T}  (N(e) = P' lessons meeting e).
   mode 0: exact subset DP (m <= 26).  mode 1: sequential importance sampling over the order of P' lessons,
   proposal q(x|T) ~ (|T|-1 + a(T\x))^(-gamma).
   stdin: n K, K lines "a b c" (all curriculum lessons), then covers: "s j1..js" until EOF.
   argv: mode S gamma seed.  stdout per cover: logf  log_se_rel  ess  (natural logs) */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
static u64 rs;
static inline u64 rnd(){ rs ^= rs<<13; rs ^= rs>>7; rs ^= rs<<17; return rs; }
static inline double urand(){ return (rnd()>>11)*(1.0/9007199254740992.0); }
int n,K; int (*Lz)[3];
int main(int argc,char**argv){
  int mode=atoi(argv[1]); int S=atoi(argv[2]); double gam=atof(argv[3]); rs=strtoull(argv[4],0,10)*2654435761ULL+88172645463325252ULL;
  if(scanf("%d %d",&n,&K)!=2) return 1;
  Lz=malloc(sizeof(int[3])*K);
  for(int i=0;i<K;i++) if(scanf("%d %d %d",&Lz[i][0],&Lz[i][1],&Lz[i][2])!=3) return 1;
  int *idx=malloc(sizeof(int)*n); char *inP=malloc(K); u64 *Nm=malloc(sizeof(u64)*K);
  int *cov=malloc(sizeof(int)*K);
  double *f=NULL; int *a=NULL; int fsz=0;
  int *nbr=malloc(sizeof(int)*K*3), *nn=malloc(sizeof(int)*K); /* per e: list of P' indices */
  int *alive=malloc(sizeof(int)*K);
  double *lw=malloc(sizeof(double)*(S>0?S:1));
  int s;
  while(scanf("%d",&s)==1){
    for(int i=0;i<s;i++) if(scanf("%d",&cov[i])!=1) return 1;
    int m=s; memset(inP,0,K); for(int p=0;p<n;p++) idx[p]=-1;
    for(int i=0;i<m;i++){ inP[cov[i]]=1; for(int q=0;q<3;q++) idx[Lz[cov[i]][q]]=i; }
    int ne=0; /* compact list of non-P' lessons */
    int *eid=alive; /* reuse temp */
    for(int e=0;e<K;e++) if(!inP[e]){
      u64 msk=0; int c=0;
      for(int q=0;q<3;q++){int x=idx[Lz[e][q]]; if(x>=0 && !(msk>>x&1)){msk|=1ULL<<x; nbr[3*ne+c++]=x;}}
      if(!msk){fprintf(stderr,"lesson %d misses W: P' not maximal\n",e); return 2;}
      Nm[ne]=msk; nn[ne]=c; ne++; }
    (void)eid;
    if(mode==0){
      if(m>26){printf("nan nan 0\n"); continue;}
      int sz=1<<m; if(sz>fsz){ free(f); free(a); f=malloc(sizeof(double)*sz); a=malloc(sizeof(int)*sz); fsz=sz; }
      memset(a,0,sizeof(int)*sz);
      for(int e=0;e<ne;e++) a[Nm[e]]++;
      for(int b=0;b<m;b++) for(int T=0;T<sz;T++) if(T>>b&1) a[T]+=a[T^(1<<b)];
      /* scale to avoid underflow: work with g(T)=f(T)*exp(...)? f >= 600^-m ok for m<=26 at K<=800 */
      f[0]=1.0;
      for(int T=1;T<sz;T++){ double acc=0; int pc=__builtin_popcount(T);
        for(int t=T;t;t&=t-1){ int b=__builtin_ctz(t); acc+=f[T^(1<<b)]; }
        f[T]=acc/(pc+a[T]); }
      printf("%.10f 0 0\n", log(f[sz-1]));
    } else {
      int *ac=malloc(sizeof(int)*m); int *rem=malloc(sizeof(int)*m); double *qq=malloc(sizeof(double)*m);
      /* per P' lesson: list of e containing it */
      int *deg=calloc(m,sizeof(int)); for(int e=0;e<ne;e++) for(int c=0;c<nn[e];c++) deg[nbr[3*e+c]]++;
      int *st=malloc(sizeof(int)*(m+1)); st[0]=0; for(int i=0;i<m;i++) st[i+1]=st[i]+deg[i];
      int *adj=malloc(sizeof(int)*(st[m]+1)); int *fill=calloc(m,sizeof(int));
      for(int e=0;e<ne;e++) for(int c=0;c<nn[e];c++){int x=nbr[3*e+c]; adj[st[x]+fill[x]++]=e;}
      for(int smp=0;smp<S;smp++){
        for(int e=0;e<ne;e++) alive[e]=1;
        for(int i=0;i<m;i++){ ac[i]=deg[i]; rem[i]=i; }
        int A=ne, R=m; double L=0;
        while(R>0){
          double tot=0;
          for(int r=0;r<R;r++){ int x=rem[r]; qq[r]=pow((double)(R-1+A-ac[x]),-gam); if(R-1+A-ac[x]==0) qq[r]=1.0; tot+=qq[r]; }
          double u=urand()*tot; int r=0; while(r<R-1 && u>=qq[r]){u-=qq[r]; r++;}
          L += -log((double)(R+A)) - log(qq[r]/tot);
          int x=rem[r]; rem[r]=rem[R-1]; R--;
          for(int k=st[x];k<st[x+1];k++){int e=adj[k]; if(alive[e]){ alive[e]=0; A--; for(int c=0;c<nn[e];c++) ac[nbr[3*e+c]]--; }}
        }
        lw[smp]=L;
      }
      double mx=-1e300; for(int i=0;i<S;i++) if(lw[i]>mx) mx=lw[i];
      double s1=0,s2=0; for(int i=0;i<S;i++){double w=exp(lw[i]-mx); s1+=w; s2+=w*w;}
      double mean=s1/S; double var=s2/S-mean*mean; if(var<0)var=0;
      double ess=s1*s1/s2;
      printf("%.10f %.6f %.2f\n", mx+log(mean), sqrt(var/S)/mean, ess);
      free(ac);free(rem);free(qq);free(deg);free(st);free(adj);free(fill);
    }
    fflush(stdout);
  }
  return 0;
}
