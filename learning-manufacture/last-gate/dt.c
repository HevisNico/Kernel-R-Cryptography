/* Separating decision-tree depth for a pair (A, B = reflection of A) on {0,1}^n.
   stdin: n, then 2^n bytes '0'/'1' marking A. Ternary code of a subcube: digit 0/1 fixed, 2 free.
   Output: dt_depth  min_codim_nonbichromatic */
#include <stdio.h>
#include <stdlib.h>
int main(void){int n; if(scanf("%d",&n)!=1) return 1; int N=1<<n; char*A=malloc(N); char*B=malloc(N);
 for(int x=0;x<N;x++){int c; do c=getchar(); while(c!='0'&&c!='1'); A[x]=c-'0';}
 for(int x=0;x<N;x++) B[x]=A[(N-1)^x];
 for(int x=0;x<N;x++) if(A[x]&&B[x]){printf("INTERSECT\n");return 0;}
 long T=1; for(int i=0;i<n;i++) T*=3; long*p3=malloc(sizeof(long)*(n+1)); p3[0]=1; for(int i=1;i<=n;i++) p3[i]=p3[i-1]*3;
 unsigned char*hA=malloc(T),*hB=malloc(T),*dep=malloc(T);
 int mincodim=n+1;
 for(long s=0;s<T;s++){ /* process in increasing code order: children (free digit replaced by 0/1) have smaller codes */
   long t=s; int firstfree=-1, nfree=0; int x=0;
   for(int i=0;i<n;i++){int d=t%3; t/=3; if(d==2){nfree++; if(firstfree<0) firstfree=i;} else if(d==1) x|=1<<i;}
   if(firstfree<0){hA[s]=A[x]; hB[s]=B[x]; dep[s]=0; if(!(hA[s]&&hB[s]) && n<mincodim) mincodim=n; continue;}
   long s0=s-2*p3[firstfree], s1=s-p3[firstfree];
   hA[s]=hA[s0]|hA[s1]; hB[s]=hB[s0]|hB[s1];
   if(!(hA[s]&&hB[s])){dep[s]=0; if(n-nfree<mincodim) mincodim=n-nfree; continue;}
   int best=255; t=s;
   for(int i=0;i<n;i++){int d=(s/p3[i])%3; if(d!=2) continue; long a=s-2*p3[i], b=s-p3[i];
     int v=dep[a]>dep[b]?dep[a]:dep[b]; if(v+1<best) best=v+1;}
   dep[s]=best;
 }
 printf("%d %d\n", dep[T-1], mincodim); return 0;}
