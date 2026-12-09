// enumerate 5-ary predicates P (32-bit truth tables), keep 3-forcing ones,
// report counts by (balanced, resilience order, degree), output representatives up to S5 x complement-of-inputs? (just canonical by S5 perm)
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
static uint32_t masks[10][8]; static int nA=0;
int main(){
  int A[10][3];
  for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)for(int c=b+1;c<5;c++){A[nA][0]=a;A[nA][1]=b;A[nA][2]=c;nA++;}
  for(int i=0;i<10;i++) for(int z=0;z<8;z++){ uint32_t m=0;
    for(int x=0;x<32;x++){ int ok=1; for(int t=0;t<3;t++){ if(((x>>A[i][t])&1)!=((z>>t)&1)) ok=0;} if(ok) m|=1u<<x; }
    masks[i][z]=m; }
  uint64_t cnt=0; FILE*f=fopen(getenv("OUT"),"w");
  for(uint64_t P=0;P<(1ull<<32);P++){
    uint32_t p=(uint32_t)P; int good=1;
    for(int i=0;i<10&&good;i++){ int h0=0,h1=0; for(int z=0;z<8;z++){ uint32_t m=masks[i][z]; uint32_t v=p&m; if(v==0)h0=1; else if(v==m)h1=1; } if(!(h0&&h1)) good=0; }
    if(good){ cnt++; fwrite(&p,4,1,f);} }
  fclose(f); printf("%llu\n",(unsigned long long)cnt); return 0; }
