// Exhaustive normalized local rank-two list relations in SL2(F4).
// g++ -O3 -std=c++17 A5-rank2-local-lists-check.cpp -o check && ./check
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
constexpr int I=65; // packed (1,0,0,1), row-major, first entry low bits
int T[4][4]={{0,0,0,0},{0,1,2,3},{0,2,3,1},{0,3,1,2}};
int M[256][256], S[4][256], D[256], A[256];
int pack(int a,int b,int c,int d){return a|(b<<2)|(c<<4)|(d<<6);}
int entry(int p,int i){return (p>>(2*i))&3;}
struct Pair {int a,b; array<int,4> v; int valid;};
void init(){
 for(int x=0;x<256;x++){
  int a=entry(x,0),b=entry(x,1),c=entry(x,2),d=entry(x,3);
  D[x]=T[a][d]^T[b][c]; A[x]=pack(d,b,c,a);
  for(int l=0;l<4;l++)S[l][x]=pack(T[l][a],T[l][b],T[l][c],T[l][d]);
  for(int y=0;y<256;y++){
   int e=entry(y,0),f=entry(y,1),g=entry(y,2),h=entry(y,3);
   M[x][y]=pack(T[a][e]^T[b][g],T[a][f]^T[b][h],T[c][e]^T[d][g],T[c][f]^T[d][h]);
  }
 }
 assert(M[I][I]==I && D[I]==1);
}
bool affine(uint64_t mask){
 if(!mask)return true; int first=__builtin_ctzll(mask); uint64_t sub=0;
 for(int x=0;x<64;x++)if(mask>>x&1)sub|=1ULL<<(x^first);
 for(int x=0;x<64;x++)if(sub>>x&1)for(int y=0;y<64;y++)if((sub>>y&1)&&!(sub>>(x^y)&1))return false;
 return true;
}
void printmat(int x){cout<<'('<<entry(x,0)<<','<<entry(x,1)<<','<<entry(x,2)<<','<<entry(x,3)<<')';}
int main(){init();vector<Pair> P;
 for(int a=0;a<256;a++)for(int b=0;b<256;b++)if((D[a]^D[b])==1){
  Pair p{a,b,{},0};bool found=false;
  for(int l=0;l<4;l++){p.v[l]=a^S[l][b];if(p.v[l]==I)found=true;if(D[p.v[l]]==1)p.valid|=1<<l;}
  if(found)P.push_back(p);
 }
 assert(P.size()==257);long long feasible=0,bad=0;map<int,long long> sizes;map<array<int,3>,long long> nonaff;
 for(auto &x:P)for(auto &y:P)for(auto &z:P){
  if((M[x.a][y.a]^M[x.b][y.b])!=A[z.a])continue;
  if((M[y.a][z.a]^M[y.b][z.b])!=A[x.a])continue;
  if((M[z.a][x.a]^M[z.b][x.b])!=A[y.a])continue;
  feasible++;uint64_t mask=0;
  for(int i=0;i<4;i++)if(x.valid>>i&1)for(int j=0;j<4;j++)if(y.valid>>j&1)for(int k=0;k<4;k++)if((z.valid>>k&1)&&M[M[x.v[i]][y.v[j]]][z.v[k]]==I)mask|=1ULL<<(i|(j<<2)|(k<<4));
  assert(mask);sizes[__builtin_popcountll(mask)]++;
  if(!affine(mask)){
   if(bad==0){cout<<"first nonaffine: ";for(auto p:{x,y,z}){printmat(p.a);cout<<' ';printmat(p.b);cout<<" | ";}cout<<"mask="<<hex<<mask<<dec<<'\n';}
   bad++;nonaff[{__builtin_popcount(x.valid),__builtin_popcount(y.valid),__builtin_popcount(z.valid)}]++;
  }
 }
 cout<<"normalized pairs="<<P.size()<<" tested="<<P.size()*P.size()*P.size()<<" feasible="<<feasible<<" nonaffine="<<bad<<'\n';
 for(auto [k,v]:sizes)cout<<"relation size "<<k<<": "<<v<<'\n';
 for(auto [k,v]:nonaff)cout<<"nonaffine domain sizes "<<k[0]<<','<<k[1]<<','<<k[2]<<": "<<v<<'\n';
 assert(feasible==20474 && bad==0);
}
