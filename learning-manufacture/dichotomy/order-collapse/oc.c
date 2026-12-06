/* Order-collapse enumerator.
 * Model: ports g_p in {0..C}; lesson T (set of ports) arrives; writes iff sum_{p in T} g_p < t and
 * (some port of T < C); a write adds dose d to each port of T, capped at C.  State is monotone and the
 * guard is monotone, so non-writers can be moved to the end WLOG and the state after a set of writes is
 * F(a)_p = min(C, sum of doses of writers on p) (order independent).
 * Hidden assignment a: lesson -> 0 (non-writer) or dose value.
 *   mode 0: dose 1.  mode 1: per-lesson fixed public dose.  mode 2: hidden free dose in {1,2}.
 *   mode 3: dose 2 if summed state == 0 else 1 (hidden, state determined).
 * R(a)  : some order of the writers of a is valid    (DP: R(a) = OR_T last [R(a-T) and cond(F(a-T),T,d_T)])
 * St(a) : static: every non-writer is a no-op at the final state F(a) (sum >= t or all ports at C)
 *         (count consistency is automatic since g := F(a)).
 * mc(a) : size of smallest unreachable sub-assignment (circuit) contained in a (255 = a reachable).
 * Input (stdin, repeated): n k mode t C id ; then k lines: dose size p1 .. ps
 * Output per instance: summary line "R id nstatic nreach ngen nbadrel nbadirr maxmc_rel minmc_rel ..." and
 * "X ..." counterexample lines (relevant ones, up to 3), "H ..." histogram of mc among relevant bad.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
static int n,k,mode,t,C,iid;
static int sz[32], pt[32][8], dfix[32];
static u64 B[33];
static int base;
static inline int getp(u64 s,int p){return (s>>(4*p))&15;}
static int OVF;
static u64 addT(u64 s,int i,int d){for(int j=0;j<sz[i];j++){int p=pt[i][j];int v=getp(s,p)+d;if(v>C){v=C;OVF=1;}s&=~((u64)15<<(4*p));s|=(u64)v<<(4*p);}return s;}
static int cond(u64 s,int i,int d){int sum=0,uns=0;for(int j=0;j<sz[i];j++){int v=getp(s,pt[i][j]);sum+=v;if(v<C)uns=1;}
  if(sum>=t||!uns)return 0; if(mode==3){int want=(sum==0)?2:1; if(d!=want)return 0;} return 1;}
static int noop(u64 s,int i){int sum=0,uns=0;for(int j=0;j<sz[i];j++){int v=getp(s,pt[i][j]);sum+=v;if(v<C)uns=1;}return (sum>=t||!uns);}
static int dose(int i,int v){ if(mode==0)return 1; if(mode==1)return dfix[i]; return v;}
/* hash set of u64 */
static u64 *hs; static unsigned char *hu; static size_t hcap;
static void hclear(size_t cap){hcap=cap;hs=realloc(hs,cap*8);hu=realloc(hu,cap);memset(hu,0,cap);}
static size_t hh(u64 x){x^=x>>33;x*=0xff51afd7ed558ccdULL;x^=x>>33;return x&(hcap-1);}
static void hadd(u64 x){size_t h=hh(x);while(hu[h]){if(hs[h]==x)return;h=(h+1)&(hcap-1);}hu[h]=1;hs[h]=x;}
static int hhas(u64 x){size_t h=hh(x);while(hu[h]){if(hs[h]==x)return 1;h=(h+1)&(hcap-1);}return 0;}

/* closed-form candidate: overlap multigraph (edge multiplicity |T cap U|) of the writers.
   mode 0, t<=C: reachable iff the multigraph is (t-1)-degenerate.
   modes 1,2 with t=2,C=2: reachable iff simple forest, dose-2 vertices have degree<=1, no dose2-dose2 edge. */
static int closed(u64 a,int base){
  int w[32],d[32],m=0; u64 x=a; for(int j=0;j<k;j++){int vj=x%base;x/=base;if(vj){w[m]=j;d[m]=dose(j,vj);m++;}}
  int M[32][32]; for(int i=0;i<m;i++)for(int j=0;j<m;j++){M[i][j]=0; if(i==j)continue;
     for(int q=0;q<sz[w[i]];q++)for(int r=0;r<sz[w[j]];r++) if(pt[w[i]][q]==pt[w[j]][r]) M[i][j]++;}
  if(mode==0){ int alive[32],deg[32]; for(int i=0;i<m;i++){alive[i]=1;deg[i]=0;for(int j=0;j<m;j++)deg[i]+=M[i][j];}
    int left=m; while(left){int f=-1; for(int i=0;i<m;i++) if(alive[i]&&deg[i]<=t-1){f=i;break;} if(f<0)return 0;
      alive[f]=0;left--; for(int j=0;j<m;j++) if(alive[j]) deg[j]-=M[f][j];} return 1; }
  /* forest test with union-find */
  int par[32]; for(int i=0;i<m;i++)par[i]=i;
  for(int i=0;i<m;i++){int dg=0; for(int j=0;j<m;j++){ if(M[i][j]>=2) return 0; dg+=M[i][j]; if(M[i][j]&&d[i]==2&&d[j]==2) return 0;}
     if(d[i]==2&&dg>1) return 0;}
  for(int i=0;i<m;i++)for(int j=i+1;j<m;j++) if(M[i][j]){int a1=i,b1=j; while(par[a1]!=a1)a1=par[a1]; while(par[b1]!=b1)b1=par[b1]; if(a1==b1) return 0; par[a1]=b1;}
  return 1;
}

/* per-port history language Gamma_R: the doses of the writers through port p must be realisable on an
   isolated port (guard evaluated on that port alone, i.e. port value before a write < t; mode 3: dose 2
   needs value 0, dose 1 needs value <= 1). */
static int gamma_ok(u64 a,int base){
  int sum[16]={0},mx[16]={0},cnt[16]={0},has2[16]={0}; u64 x=a;
  for(int j=0;j<k;j++){int vj=x%base;x/=base;if(!vj)continue;int d=dose(j,vj);
    for(int q=0;q<sz[j];q++){int p=pt[j][q];sum[p]+=d;cnt[p]++;if(d>mx[p])mx[p]=d;if(d==2)has2[p]=1;}}
  for(int p=0;p<n;p++){ if(!cnt[p])continue;
    if(mode==3){ if(has2[p]){ if(cnt[p]!=1) return 0;} else if(cnt[p]>2) return 0; }
    else { int b=sum[p]-mx[p]; if(b>C)b=C; if(b>=t) return 0; } }
  return 1;
}
int main(){
  while(scanf("%d %d %d %d %d %d",&n,&k,&mode,&t,&C,&iid)==6){
    for(int i=0;i<k;i++){scanf("%d %d",&dfix[i],&sz[i]);for(int j=0;j<sz[i];j++)scanf("%d",&pt[i][j]);}
    base=(mode>=2)?3:2; B[0]=1; for(int i=1;i<=k;i++)B[i]=B[i-1]*base;
    u64 N=B[k];
    u64 *F=malloc(N*8); unsigned char *R=malloc(N), *mc=malloc(N), *St=malloc(N), *nw=malloc(N), *ov=malloc(N);
    F[0]=0;R[0]=1;mc[0]=255;nw[0]=0;ov[0]=0;
    for(u64 a=1;a<N;a++){
      /* lowest nonzero digit */
      u64 x=a;int i=0; while(x%base==0){x/=base;i++;} int v=x%base;
      u64 a0=a-v*B[i]; OVF=0; F[a]=addT(F[a0],i,dose(i,v)); nw[a]=nw[a0]+1; ov[a]=ov[a0]|OVF;
      int r=0,m=255,allsub=1;
      x=a;
      for(int j=0;j<k;j++){int vj=x%base;x/=base;if(!vj)continue;u64 b=a-vj*B[j];
        if(R[b]&&cond(F[b],j,dose(j,vj))) r=1;
        if(!R[b])allsub=0; if(mc[b]<m)m=mc[b];}
      R[a]=r; if(r)mc[a]=255; else mc[a]=allsub?nw[a]:m;
    }
    /* static */
    long nst=0,nre=0; size_t cap=1; while(cap<4*N)cap<<=1; hclear(cap);
    for(u64 a=0;a<N;a++){u64 x=a;int ok=getenv("GAMMA")?gamma_ok(a,base):!(mode==0&&t<=C&&ov[a]);for(int j=0;j<k;j++){int vj=x%base;x/=base;if(!vj&&!noop(F[a],j)){ok=0;break;}}
      St[a]=ok; if(ok){nst++; if(R[a]){nre++;hadd(F[a]); if(getenv("DUMP")){printf("A %d ",iid);u64 y=a;for(int j=0;j<k;j++){printf("%d",(int)(y%base));y/=base;}printf("\n");}}}}
    long ngen=0; /* count distinct genuine */
    for(size_t h=0;h<hcap;h++)ngen+=hu[h];
    long badrel=0,badirr=0; int maxmc=0,minmc=255; long hist[33]; memset(hist,0,sizeof hist);
    int printed=0;
    /* also count circuits (minimal unreachable, any) by size and common-port property */
    long circ[33],circc[33]; memset(circ,0,sizeof circ); memset(circc,0,sizeof circc);
    for(u64 a=1;a<N;a++){ if(!R[a]&&mc[a]==nw[a]){ /* circuit iff all subs reachable */
        u64 x=a; int allsub=1; for(int j=0;j<k;j++){int vj=x%base;x/=base;if(vj&&!R[a-vj*B[j]]){allsub=0;break;}}
        if(allsub){circ[nw[a]]++; /* common port? */
          int cnt[16]={0}; x=a; for(int j=0;j<k;j++){int vj=x%base;x/=base;if(vj)for(int q=0;q<sz[j];q++)cnt[pt[j][q]]++;}
          int cp=0; for(int p=0;p<n;p++) if(cnt[p]==nw[a]) cp=1; if(cp)circc[nw[a]]++; }}}
    for(u64 a=0;a<N;a++){ if(St[a]&&!R[a]){ if(hhas(F[a])){badrel++; hist[mc[a]<33?mc[a]:32]++; if(mc[a]>maxmc)maxmc=mc[a]; if(mc[a]<minmc)minmc=mc[a];
          if(printed<3){printed++; printf("X %d g=",iid); for(int p=0;p<n;p++)printf("%d",getp(F[a],p)); printf(" a=");
            u64 x=a; for(int j=0;j<k;j++){printf("%d",(int)(x%base));x/=base;} printf(" mc=%d\n",mc[a]);}
        } else badirr++; }}
    if(getenv("TARGET")){int L=atoi(getenv("TARGET")); u64 a=0; for(int i=0;i<L;i++)a+=B[i];
      printf("T %d St=%d R=%d gen=%d mc=%d\n",iid,St[a],R[a],hhas(F[a]),mc[a]);}
    printf("R %d nst=%ld nre=%ld ngen=%ld badrel=%ld badirr=%ld maxmc=%d minmc=%d",iid,nst,nre,ngen,badrel,badirr,maxmc,minmc==255?-1:minmc);
    printf(" circ="); for(int s=1;s<=k&&s<33;s++) if(circ[s]) printf("%d:%ld/%ld,",s,circ[s],circc[s]);
    long mism=-1; if(k<=14&&((mode==0&&t<=C)||((mode==1||mode==2)&&t==2&&C==2))){mism=0; for(u64 a=0;a<N;a++) if(closed(a,base)!=R[a]) mism++;}
    printf(" closedmism=%ld\n",mism); fflush(stdout);
    free(F);free(R);free(mc);free(St);free(nw);free(ov);
  }
  return 0;
}
