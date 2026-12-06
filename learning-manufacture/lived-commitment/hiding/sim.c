/* brute-force: random orders, greedy; count outputs P (as lesson-id bitmask, K<=128) that reach target W.
   stdin: K W(as u64) then K masks (u64). argv: M seed. stdout: "lo hi count" per distinct P, then "TOTAL hits M" */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64;
static u64 s; static inline u64 rnd(){s^=s<<13;s^=s>>7;s^=s<<17;return s;}
#define HS (1<<16)
u64 klo[HS],khi[HS]; long cnt[HS];
int main(int argc,char**argv){ long M=atol(argv[1]); s=strtoull(argv[2],0,10)*0x9E3779B97F4A7C15ULL+1;
 int K; u64 W; scanf("%d %lu",&K,&W); u64 m[128]; for(int i=0;i<K;i++) scanf("%lu",&m[i]);
 int ord[128]; for(int i=0;i<K;i++) ord[i]=i; long hits=0;
 for(long t=0;t<M;t++){ for(int i=K-1;i>0;i--){int j=rnd()%(i+1); int x=ord[i];ord[i]=ord[j];ord[j]=x;}
   u64 used=0,lo=0,hi=0; for(int i=0;i<K;i++){int j=ord[i]; if(!(used&m[j])){used|=m[j]; if(j<64) lo|=1ULL<<j; else hi|=1ULL<<(j-64);}}
   if(used!=W) continue; hits++;
   u64 h=(lo*0x9E3779B97F4A7C15ULL ^ hi*0xC2B2AE3D27D4EB4FULL)>>48;
   while(cnt[h] && (klo[h]!=lo||khi[h]!=hi)) h=(h+1)&(HS-1);
   klo[h]=lo;khi[h]=hi;cnt[h]++; }
 for(int h=0;h<HS;h++) if(cnt[h]) printf("%lu %lu %ld\n",klo[h],khi[h],cnt[h]);
 printf("TOTAL %ld %ld\n",hits,M); return 0;}
