// (1) exact face counts p_0..p_kmax of the flag complex (enumeration, last level by popcount);
//     rigorous bound: if p_0<...<p_k0 then the mode K* >= k0.
// (2) MCMC estimate of the mean face size under the uniform measure on all faces (hardcore Glauber, lambda=1);
//     the mode is within 1 of the mean for the exact instances we checked.
// usage: prefmc kmax sweeps chains < instance(srpc format)
#include <bits/stdc++.h>
using namespace std; int NV,AW; vector<vector<uint64_t>> adj; typedef unsigned __int128 u128; vector<u128> cnt; int KMAX;
void rec(int depth, vector<uint64_t>& cand){ // cand = allowed vertices (> last, non-conflicting)
  int c=0; for(auto x:cand) c+=__builtin_popcountll(x); cnt[depth+1]+=c; if(depth+1>=KMAX) return;
  vector<uint64_t> nc(AW); for(int w=0;w<AW;w++){ uint64_t x=cand[w]; while(x){ int v=w*64+__builtin_ctzll(x); x&=x-1;
      // next candidates: in cand, index > v, not adjacent to v
      for(int k=0;k<AW;k++){ uint64_t m = k<(v>>6)?0: (k==(v>>6)? (((v&63)==63)?0:(~0ULL<<((v&63)+1))) : ~0ULL); nc[k]=cand[k]&m&~adj[v][k]; }
      rec(depth+1,nc); } } }
int main(int argc,char**argv){ KMAX=atoi(argv[1]); long long sweeps=atoll(argv[2]); int chains=atoi(argv[3]); int nc_,na; if(scanf("%d %d %d",&NV,&nc_,&na)!=3) return 1; AW=(NV+63)/64; adj.assign(NV,vector<uint64_t>(AW,0)); vector<vector<int>> nb(NV);
  for(int i=0;i<nc_;i++){int a,b; if(scanf("%d %d",&a,&b)!=2) return 1; adj[a][b>>6]|=1ULL<<(b&63); adj[b][a>>6]|=1ULL<<(a&63); nb[a].push_back(b); nb[b].push_back(a);}
  cnt.assign(KMAX+1,0); cnt[0]=1; vector<uint64_t> all(AW,0); for(int i=0;i<NV;i++) all[i>>6]|=1ULL<<(i&63); if(KMAX>0) rec(0,all);
  printf("PREFIX"); for(auto x:cnt) printf(" %.6g",(double)x); int k0=0; while(k0<KMAX && cnt[k0+1]>cnt[k0]) k0++; printf("\nKSTAR_LOWER %d%s\n",k0, k0==KMAX?"+":"");
  // MCMC
  mt19937_64 rng(12345); vector<double> means;
  for(int ch=0;ch<chains;ch++){ vector<char> in(NV,0); vector<int> blk(NV,0); int sz=0; double acc=0; long long n=0; long long steps=sweeps*NV;
    for(long long s=0;s<steps;s++){ int v=rng()%NV; bool want=rng()&1; if(want){ if(!in[v] && blk[v]==0){ in[v]=1; sz++; for(int u:nb[v]) blk[u]++; } } else if(in[v]){ in[v]=0; sz--; for(int u:nb[v]) blk[u]--; }
      if(s>=steps/5 && (s%NV)==0){ acc+=sz; n++; } }
    means.push_back(acc/n); }
  double m=0; for(double x:means) m+=x; m/=means.size(); double v=0; for(double x:means) v+=(x-m)*(x-m); v/= max(1,(int)means.size()-1);
  printf("MCMC_MEAN %.3f SE %.3f\n",m,sqrt(v/means.size())); }
