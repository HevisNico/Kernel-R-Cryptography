/* Dancing-links exact-cover enumerator (Knuth Algorithm X, min-size column).
   stdin: m t, then t lines "a b c" (column ids 0..m-1).  argv: cap tlim_seconds.
   stdout: one line per solution (row ids), then "END count complete(0/1) nodes". */
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
static int *L,*R,*U,*D,*C,*S,*ROW; static int root;
static long cap, cnt=0, nodes=0; static double tlim, t0; static int aborted=0; static int *sol;
static double now(){struct timespec ts; clock_gettime(CLOCK_MONOTONIC,&ts); return ts.tv_sec+ts.tv_nsec*1e-9;}
static void cover(int c){L[R[c]]=L[c];R[L[c]]=R[c];
  for(int i=D[c];i!=c;i=D[i]) for(int j=R[i];j!=i;j=R[j]){U[D[j]]=U[j];D[U[j]]=D[j];S[C[j]]--;}}
static void uncover(int c){for(int i=U[c];i!=c;i=U[i]) for(int j=L[i];j!=i;j=L[j]){S[C[j]]++;U[D[j]]=j;D[U[j]]=j;}
  L[R[c]]=c;R[L[c]]=c;}
static void search(int k){
  if(aborted) return;
  if((++nodes & 4095)==0 && now()-t0>tlim){aborted=1;return;}
  if(R[root]==root){ for(int i=0;i<k;i++) printf("%d ",sol[i]); printf("\n"); if(++cnt>=cap) aborted=1; return;}
  int c=R[root],best=c; for(int j=R[root];j!=root;j=R[j]) if(S[j]<S[best]) best=j;
  c=best; if(S[c]==0) return;
  cover(c);
  for(int r=D[c];r!=c;r=D[r]){ sol[k]=ROW[r];
    for(int j=R[r];j!=r;j=R[j]) cover(C[j]);
    search(k+1);
    for(int j=L[r];j!=r;j=L[j]) uncover(C[j]);
    if(aborted) break; }
  uncover(c);
}
int main(int argc,char**argv){
  cap=atol(argv[1]); tlim=atof(argv[2]); int m,t; if(scanf("%d %d",&m,&t)!=2) return 1;
  int N=m+1+3*t+1; L=malloc(N*sizeof(int));R=malloc(N*sizeof(int));U=malloc(N*sizeof(int));D=malloc(N*sizeof(int));
  C=malloc(N*sizeof(int));S=malloc(N*sizeof(int));ROW=malloc(N*sizeof(int)); sol=malloc((m+1)*sizeof(int));
  root=m; for(int i=0;i<=m;i++){L[i]=(i+m)%(m+1);R[i]=(i+1)%(m+1);U[i]=D[i]=i;S[i]=0;C[i]=i;}
  int nx=m+1;
  for(int r=0;r<t;r++){int a[3]; scanf("%d %d %d",&a[0],&a[1],&a[2]); int first=nx;
    for(int q=0;q<3;q++){int c=a[q],x=nx++; C[x]=c;ROW[x]=r;S[c]++; U[x]=U[c];D[x]=c;D[U[c]]=x;U[c]=x;
      if(q==0){L[x]=R[x]=x;} else {L[x]=L[first];R[x]=first;R[L[first]]=x;L[first]=x;}}}
  t0=now(); search(0);
  printf("END %ld %d %ld\n",cnt,!aborted,nodes); return 0;}
