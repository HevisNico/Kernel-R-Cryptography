// Fast adversarial greedy for the stifled (MN-respectful) boundary.
// usage: bndc k ttHex n Delta wiring(0=rand,1=reg) restarts maxsize seed
// prints, per size t, the minimum boundary found, and s* = first t with boundary 0.
#include <bits/stdc++.h>
using namespace std;
int k; int AFF=0; int LEX=0; int PAIRED=0; vector<vector<int>> S; vector<int> Y; vector<vector<int>> occ; vector<int> FS[2];
vector<int> cnt; vector<char> inU;
int contrib(int j){ int uq=0; for(int p=0;p<k;p++) if(cnt[S[j][p]]==1) uq|=1<<p;
  if(LEX){ // xorAnd polynomial repair under a lex-type order: unique linear p above every non-unique var of j
    int mx=-1; for(int q=0;q<5;q++) if(!((uq>>q)&1)) mx=max(mx,S[j][q]);
    for(int q=0;q<3;q++) if(((uq>>q)&1) && S[j][q]>mx) return 1; return 0; }
  if(AFF){ // xorAnd affine repair (deglex, order = variable index): a unique AND var (set to 0) and a
           // unique linear var p whose index exceeds every SHARED linear var of j (unique ones are set to 0)
    if(!((uq>>3)&1) && !((uq>>4)&1)) return 0;
    int mx=-1; for(int q=0;q<3;q++) if(!((uq>>q)&1)) mx=max(mx,S[j][q]);
    for(int q=0;q<3;q++) if(((uq>>q)&1) && S[j][q]>mx) return 1;
    return 0; }
  for(int F:FS[Y[j]]) if((F&uq)==F) return 1; return 0; }
int main(int argc,char**argv){
  k=atoi(argv[1]); if(getenv("AFF")) AFF=1; if(getenv("LEX")) LEX=1; if(getenv("PAIRED")) PAIRED=1; unsigned long long tt=strtoull(argv[2],0,16); int n=atoi(argv[3]); double D=atof(argv[4]);
  int reg=atoi(argv[5]),R=atoi(argv[6]),maxs=atoi(argv[7]); mt19937_64 rng(atoll(argv[8]));
  int m=(int)llround(D*n);
  auto P=[&](int a){return (int)((tt>>a)&1);};
  // forcing sets (all, not only minimal) per b
  for(int F=0;F<(1<<k);F++) for(int b=0;b<2;b++){ bool any=false;
    for(int a=0;a<(1<<k)&&!any;a++){ if(a&~F) continue; bool ok=true;
      for(int c=0;c<(1<<k);c++){ if(c&F) continue; if(P(a|c)!=b){ok=false;break;} } if(ok) any=true; }
    if(any) FS[b].push_back(F); }
  S.assign(m,vector<int>(k));
  if(!reg){ for(int j=0;j<m;j++){ set<int> s; while((int)s.size()<k) s.insert(rng()%n); vector<int> v(s.begin(),s.end()); shuffle(v.begin(),v.end(),rng); S[j]=v; } }
  else { vector<int> slots; for(int v=0;v<n;v++) for(int r=0;r<(m*k)/n;r++) slots.push_back(v); while((int)slots.size()<m*k) slots.push_back(rng()%n);
    shuffle(slots.begin(),slots.end(),rng); for(int j=0;j<m;j++) for(int p=0;p<k;p++) S[j][p]=slots[j*k+p];
    auto bad=[&](int j){ set<int> s(S[j].begin(),S[j].end()); return (int)s.size()<k; };
    for(int it=0;it<50000000;it++){ bool any=false; for(int j=0;j<m;j++) if(bad(j)){ any=true; int j2=rng()%m,p=rng()%k,q=rng()%k; swap(S[j][p],S[j2][q]); } if(!any) break; } }
  if(PAIRED){ for(int j=0;j+1<m;j+=2){ S[j+1][3]=S[j][3]; S[j+1][4]=S[j][4];
      set<int> s0(S[j+1].begin(),S[j+1].end()); while((int)s0.size()<k){ for(int q=0;q<3;q++){ S[j+1][q]=rng()%n; } s0=set<int>(S[j+1].begin(),S[j+1].end()); } } }
  Y.resize(m); for(int j=0;j<m;j++) Y[j]=rng()&1;
  occ.assign(n,{}); for(int j=0;j<m;j++) for(int v:S[j]) occ[v].push_back(j);
  cnt.assign(n,0); inU.assign(m,0);
  vector<int> best(maxs+1,INT_MAX), bestN(maxs+1,INT_MAX); long sstar_sum=0; int sstar_min=INT_MAX, nst=0;
  for(int r=0;r<R;r++){
    vector<int> U; int j0=rng()%m; U.push_back(j0); inU[j0]=1; for(int v:S[j0]) cnt[v]++;
    int bnd=contrib(j0), nN=k; int sstar=-1;
    while((int)U.size()<maxs){
      vector<int> cand; for(int j:U) for(int v:S[j]) for(int c:occ[v]) if(!inU[c]) cand.push_back(c);
      sort(cand.begin(),cand.end()); cand.erase(unique(cand.begin(),cand.end()),cand.end());
      if(cand.empty()) break;
      shuffle(cand.begin(),cand.end(),rng); if(cand.size()>600) cand.resize(600);
      tuple<int,int,int> bs(INT_MAX,INT_MAX,-1);
      for(int c:cand){
        // affected constraints in U: those sharing a var of c
        vector<int> aff; for(int v:S[c]) for(int a:occ[v]) if(inU[a]) aff.push_back(a);
        sort(aff.begin(),aff.end()); aff.erase(unique(aff.begin(),aff.end()),aff.end());
        int before=0; for(int a:aff) before+=contrib(a);
        int addN=0; for(int v:S[c]){ if(cnt[v]==0) addN++; cnt[v]++; }
        int after=0; for(int a:aff) after+=contrib(a); after+=contrib(c);
        for(int v:S[c]) cnt[v]--;
        tuple<int,int,int> sc(bnd-before+after,nN+addN,c); if(sc<bs) bs=sc;
      }
      int c=get<2>(bs); U.push_back(c); inU[c]=1; for(int v:S[c]) cnt[v]++; bnd=get<0>(bs); nN=get<1>(bs);
      int t=U.size(); best[t]=min(best[t],bnd); bestN[t]=min(bestN[t],nN);
      if(bnd==0&&sstar<0){ sstar=t; }
    }
    if(sstar>0){ sstar_sum+=sstar; nst++; sstar_min=min(sstar_min,sstar);} 
    for(int j:U){ inU[j]=0; for(int v:S[j]) cnt[v]--; }
  }
  printf("k=%d tt=%s n=%d m=%d reg=%d restarts=%d  s*_min=%d s*_mean=%.1f (hit %d/%d)\n",k,argv[2],n,m,reg,R,sstar_min==INT_MAX?-1:sstar_min,nst?(double)sstar_sum/nst:-1.0,nst,R);
  for(int t=2;t<=maxs;t++) if(best[t]!=INT_MAX && (t<=5||t%(maxs/10>0?maxs/10:1)==0)) printf("  t=%d minBnd=%d ratio=%.3f minN/t=%.3f\n",t,best[t],(double)best[t]/t,(double)bestN[t]/t);
}
