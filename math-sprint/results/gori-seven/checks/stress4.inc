#include <random>
#include <numeric>
int main(){
  generate();
  // Examine orbits under all 8! permutations, using the generated boundary list.
  map<int,int> cnt;
  set<Shell> used;
  for(auto &s:shells){
    if(used.count(s)) continue;
    int mask=0;
    for(int f:s)for(int a:decode4(f))mask|=1<<a;
    cnt[__builtin_popcount(mask)]++;
    array<int,8> p={0,1,2,3,4,5,6,7};
    do{
      Shell t;
      for(int f:s){
        auto F=decode4(f);for(auto &x:F)x=p[x];
        t.push_back((f>0?1:-1)*encode4(F));
      }
      used.insert(normalize(t));
    }while(next_permutation(p.begin(),p.end()));
  }
  assert(used==shells);
  for(auto p:cnt)cout<<"orbits "<<p.first<<" "<<p.second<<endl;
  // Obtain test hulls by brute-force determinants on generic integer point sets.
  std::mt19937 rng(72423);
  for(int it=0;it<3000;it++){
    int A[8][4];for(auto &v:A)for(int &x:v)x=int(rng()%51)-25;
    Shell s;
    bool gen=true;
    for(auto q:quads){
      auto f=decode4(q.facet);
      int cnt=0;
      for(int v=0;v<8;v++)if(q.mask>>v&1){
        Side p={0,1,2,3};long long det=0;
        do{
          Side t=p;
          long long z=signperm(t);
          for(int j=0;j<4;j++)z*=A[f[j]][p[j]]-A[v][p[j]];
          det+=z;
        }while(next_permutation(p.begin(),p.end()));
        if(!det)gen=false;
        cnt+=(det>0?1:-1);
      }
      if(abs(cnt)==4)s.push_back(q.facet*(cnt/4));
    }
    if(!gen){it--;continue;}
    assert(shells.count(normalize(s)));
  }
  cout<<"All 3000 generic samples found"<<endl;
}
