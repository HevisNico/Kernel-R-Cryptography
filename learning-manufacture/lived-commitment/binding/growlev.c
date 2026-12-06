// Dedicated small-switch growth search (exact, iterative deepening on m=|A|=|B|).
// Canonical form: seed = minimum-index lesson of the switch, placed in A; all others have index > seed.
// Branch: most-constrained frontier port (covered by exactly one side), choose a lesson on the other side.
// Prune: #A-only frontier ports <= 3*(m-|B|), #B-only <= 3*(m-|A|).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n,k,*L,*deg,**inc; char *cov[2]; int cnt[2]; int m_target; long long nodes,limit; int seed;
int stackL[2][4096]; int found=0; int *alive;
int fr[2]; int pst[100000], np_=0; // fr[s] = number of ports covered by side s only
static inline int ok(int l,int side){ if(!alive[l]||l<=seed) return 0; for(int t=0;t<3;t++) if(cov[side][L[3*l+t]]) return 0; return 1;}
static void add(int l,int side,int d){ for(int t=0;t<3;t++){int p=L[3*l+t]; if(!cov[!side][p]) pst[np_++]=p; cov[side][p]=1; if(cov[!side][p]) fr[!side]--; else fr[side]++;} stackL[side][cnt[side]++]=l;}
static void rem(int l,int side){ cnt[side]--; for(int t=2;t>=0;t--){int p=L[3*l+t]; cov[side][p]=0; if(!cov[!side][p]) np_--; if(cov[!side][p]) fr[!side]++; else fr[side]--;}}
static void dfs(void){
  nodes++; if(found||nodes>limit) return;
  if(fr[0]==0&&fr[1]==0){found=1;return;}
  if(fr[0]>3*(m_target-cnt[1])||fr[1]>3*(m_target-cnt[0])) return;
  // most-constrained frontier port
  int best=-1,bs=0,bc=1<<30;
  for(int q=0;q<np_;q++){ int p=pst[q]; int s; if(cov[0][p]&&!cov[1][p]) s=1; else if(cov[1][p]&&!cov[0][p]) s=0; else continue; // s = side that must cover p
    if(cnt[s]>=m_target) return;
    int c=0; for(int j=0;j<deg[p];j++) if(ok(inc[p][j],s)) c++;
    if(c<bc){bc=c;best=p;bs=s; if(c==0) return;} }
  for(int j=0;j<deg[best]&&!found;j++){int l=inc[best][j]; if(!ok(l,bs)) continue; add(l,bs,0); dfs(); if(found) return; rem(l,bs);}
}
int main(int argc,char**argv){
  int maxm=atoi(argv[1]); limit=atoll(argv[2]);
  if(scanf("%d %d",&n,&k)!=2) return 1; L=malloc(sizeof(int)*3*k); alive=malloc(sizeof(int)*k);
  for(int i=0;i<k;i++){ if(scanf("%d %d %d %d",&L[3*i],&L[3*i+1],&L[3*i+2],&alive[i])!=4) return 1;}
  deg=calloc(n,sizeof(int)); for(int i=0;i<3*k;i++) if(alive[i/3]) deg[L[i]]++;
  inc=malloc(sizeof(int*)*n); for(int p=0;p<n;p++){inc[p]=malloc(sizeof(int)*(deg[p]+1)); deg[p]=0;}
  for(int i=0;i<k;i++) if(alive[i]) for(int t=0;t<3;t++){int p=L[3*i+t]; inc[p][deg[p]++]=i;}
  cov[0]=calloc(n,1); cov[1]=calloc(n,1);
  nodes=0;
  for(m_target=2;m_target<=maxm&&!found&&nodes<=limit;m_target++){
    for(seed=-1;seed<k-1&&!found&&nodes<=limit;){ int s0=seed+1; if(!alive[s0]){seed=s0;continue;}
      seed=s0; // seed lesson index s0 is in A; others must be > s0
      seed=s0-0; int save=seed; seed=s0; // ok() requires l>seed so seed lesson itself added directly
      add(s0,0,0); dfs(); if(!found) rem(s0,0); seed=save; }
    fprintf(stderr,"LEVEL %d %lld\n",m_target,nodes);
    if(found) break;
  }
  if(found){ printf("FOUND %d %lld\nA",m_target,nodes); for(int i=0;i<cnt[0];i++) printf(" %d",stackL[0][i]); printf("\nB"); for(int i=0;i<cnt[1];i++) printf(" %d",stackL[1][i]); printf("\n"); }
  else printf("NONE %d %lld\n",m_target,nodes);
  return 0;
}
