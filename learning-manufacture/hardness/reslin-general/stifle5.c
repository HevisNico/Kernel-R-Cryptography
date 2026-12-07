// Enumerate all 5-ary Boolean functions; keep those that are 2-stifled for both
// output values (every pair of positions can be left free while the other 3 are
// fixed so that P is constant b, for b=0 and b=1), balanced, and 1-resilient.
#include <stdio.h>
#include <stdint.h>
int main(){
  uint32_t face[10][8]; int np=0;
  for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){
    int others[3],c=0; for(int t=0;t<5;t++) if(t!=i&&t!=j) others[c++]=t;
    for(int a=0;a<8;a++){ uint32_t m=0;
      for(int x=0;x<32;x++){ int ok=1; for(int r=0;r<3;r++) if(((x>>others[r])&1)!=((a>>r)&1)) ok=0; if(ok) m|=1u<<x; }
      face[np][a]=m; }
    np++; }
  uint32_t half[5][2]; for(int i=0;i<5;i++){half[i][0]=half[i][1]=0; for(int x=0;x<32;x++) half[i][(x>>i)&1]|=1u<<x;}
  long cnt=0,cntb=0,cntr=0; FILE*f=fopen("stifle5.txt","w");
  uint32_t tt=0;
  do{
    int ok=1;
    for(int p=0;p<10&&ok;p++){ int h0=0,h1=0; for(int a=0;a<8;a++){ uint32_t m=face[p][a]; if((tt&m)==m) h1=1; if((tt&m)==0) h0=1; } if(!(h0&&h1)) ok=0; }
    if(ok){ cnt++;
      if(__builtin_popcount(tt)==16){ cntb++;
        int res=1; for(int i=0;i<5;i++) if(__builtin_popcount(tt&half[i][0])!=8) res=0;
        if(res){cntr++;} fprintf(f,"%08x\n",tt); }
    }
    tt++;
  }while(tt!=0);
  fclose(f);
  printf("2-stifled: %ld  balanced: %ld  balanced+1-resilient: %ld\n",cnt,cntb,cntr);
}
