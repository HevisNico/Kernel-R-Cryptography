/* Exact separating decision-tree depth for (A, B = reflection of A) on {0,1}^n, n <= 20.
   One byte per ternary subcube code: bit7 = has A point, bit6 = has B point, bits0-5 = depth.
   Also: kappa1 = min #ones of an all-ones restriction whose subcube has no A point (all-ones Delayer depth),
         mincodim = min codimension of a non-bichromatic subcube.
   stdin: n, then 2^n chars '0'/'1' marking A.  Output: dt_depth kappa1 mincodim */
#include <stdio.h>
#include <stdlib.h>
int main(void){int n; if(scanf("%d",&n)!=1) return 1; int N=1<<n; char*A=malloc(N);
 for(int x=0;x<N;x++){int c; do c=getchar(); while(c!='0'&&c!='1'); A[x]=c-'0';}
 for(int x=0;x<N;x++) if(A[x]&&A[(N-1)^x]){printf("INTERSECT\n");return 0;}
 long p3[32]; p3[0]=1; for(int i=1;i<=n;i++) p3[i]=p3[i-1]*3; long T=p3[n];
 unsigned char*S=malloc(T); if(!S){printf("NOMEM\n");return 1;}
 int dig[32]={0}; int x=0, nfree=0, nones=0; int mincodim=n+1, kappa1=n+1;
 for(long s=0;s<T;s++){
   if(s){ /* odometer increment of ternary digits */
     int i=0; while(dig[i]==2){dig[i]=0; nfree--; i++;} dig[i]++;
     if(dig[i]==1){x|=1<<i; nones++;} else {x&=~(1<<i); nones--; nfree++;}
     /* digits below i reset to 0: clear their bits in x (they were 2=free, no bit) */
   }
   if(nfree==0){int a=A[x], b=A[(N-1)^x]; S[s]=(a<<7)|(b<<6);
     if(!(a&&b)){ if(n<mincodim) mincodim=n; if(!a && nones==n && n<kappa1) kappa1=n; } continue;}
   int ff=0; while(dig[ff]!=2) ff++;
   unsigned char c0=S[s-2*p3[ff]], c1=S[s-p3[ff]]; unsigned char h=(c0|c1)&0xC0;
   if(h!=0xC0){S[s]=h; int cod=n-nfree; if(cod<mincodim) mincodim=cod; if(!(h&0x80) && nones==cod && cod<kappa1) kappa1=cod; continue;}
   int best=63;
   for(int i=0;i<n;i++) if(dig[i]==2){int a=S[s-2*p3[i]]&63, b=S[s-p3[i]]&63; int v=(a>b?a:b)+1; if(v<best) best=v;}
   S[s]=h|best;
 }
 printf("%d %d %d\n", S[T-1]&63, kappa1, mincodim); return 0;}
