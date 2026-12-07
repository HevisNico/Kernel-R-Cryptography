// best agreement of MAJ5 with polynomials of degree <= d (d=2,3), exhaustive Gray code
#include <stdio.h>
#include <stdint.h>
int main(){ uint32_t f=0; for(int x=0;x<32;x++) if(__builtin_popcount(x)>=3) f|=1u<<x;
 for(int d=1;d<=3;d++){ uint32_t mt[32]; int k=0;
  for(int m=0;m<32;m++) if(__builtin_popcount(m)<=d){ uint32_t t=0; for(int x=0;x<32;x++) if((x&m)==m) t|=1u<<x; mt[k++]=t; }
  uint32_t q=0; int best=0; uint32_t bq=0;
  for(uint64_t c=1;c<(1ull<<k);c++){ q^=mt[__builtin_ctzll(c)]; int a=32-__builtin_popcount(q^f); int s=a>16?a:32-a; if(s>best){best=s;bq=q;} }
  printf("d=%d mons=%d best agreement %d/32 corr %.4f  diffset=%08x\n",d,k,best,(2.0*best-32)/32,bq^f);}
}
