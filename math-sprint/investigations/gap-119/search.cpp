#include <bits/stdc++.h>
using namespace std;
using P=pair<int,int>;
using V=vector<P>;
int cross(P p,P q,P r){return (q.first-p.first)*(r.second-p.second)-(q.second-p.second)*(r.first-p.first);}
V hull(V a){
 sort(a.begin(),a.end());a.erase(unique(a.begin(),a.end()),a.end());
 if(a.size()<3)return a;
 V r;
 for(int rep=0;rep<2;rep++){
  int start=r.size();
  for(P p:a){while((int)r.size()>=start+2&&cross(r[r.size()-2],r.back(),p)<=0)r.pop_back();r.push_back(p);}
  r.pop_back();reverse(a.begin(),a.end());
 }
 return r;
}
int area2(const V&a){int s=0;P p=a.back();for(P q:a){s+=cross({0,0},p,q);p=q;}return s;}
V translate(V v,int x,int y){for(P &p:v)p.first+=x,p.second+=y;return v;}
int mix2(const V&a,const V&b){
 int m=0;P p=a.back();
 for(P q:a){int h=INT_MIN;for(P r:b)h=max(h,(q.second-p.second)*r.first-(q.first-p.first)*r.second);m+=h;p=q;}
 return m;
}
struct Layer{int x,y,n,d,ar;V q,k,pts;};
vector<Layer> ls;
vector<int> at[8][15][5];
struct Cut{int d;V edges;};
vector<Cut> cuts;
void gen(V v,int d){
 cuts.push_back({d,v});
 for(int i=1;i<=4-d;i++)for(int j=1;j<=4-d;j++){
  if(v.size()&&v.back().second*i<=j*v.back().first)continue;
  int cost=i+j-gcd(i,j);
  if(d+cost<=4){V w=v;w.push_back({i,j});gen(w,d+cost);}
 }
}
int cc[4];set<V> seen;
void make(int x,int y,int idx,int used){
 if(idx<4){for(int j=0;j<(int)cuts.size();j++)if(used+cuts[j].d<=4){cc[idx]=j;make(x,y,idx+1,used+cuts[j].d);}return;}
 V v;
 for(int i=0;i<x;i++)for(int j=0;j<y;j++){
  bool ok=true;
  for(int r=0;r<4&&ok;r++){
   int a=(r&1)?x-1-i:i,b=(r&2)?y-1-j:j;
   int s=0,t=0;for(auto [u,w]:cuts[cc[r]].edges)t+=w;
   for(auto [u,w]:cuts[cc[r]].edges){
    if((a-s)*w+(b-t)*u<0){ok=false;break;}s+=u;t-=w;
   }
  }
  if(ok)v.emplace_back(i,j);
 }
 if(v.empty())return;
 V q=hull(v);
 int mi=999,ma=-999;for(auto [i,j]:q)mi=min(mi,j),ma=max(ma,j);
 if(q[0].first||v.back().first!=x-1||mi||ma!=y-1||!seen.insert(q).second)return;
 V k;for(auto [i,j]:q)for(int a:{0,1})for(int b:{0,1})k.emplace_back(i+a,j+b);
 k=hull(k);
 int ar=area2(k),n=v.size(),d=ar-2*n;
 if(d<0||d>4||n>121)return;
 at[x][y][d].push_back(ls.size());ls.push_back({x,y,n,d,ar,q,k,v});
}
struct Edge{int j,l,b,v,f,g;V u;};
vector<vector<Edge>> edges;
void build(int i){
 auto &a=ls[i];int maxv=5-a.d;
 for(int l=-maxv;l<=maxv;l++)for(int r=-maxv;r<=maxv;r++)
 for(int b=-maxv;b<=maxv;b++)for(int t=-maxv;t<=maxv;t++){
  int v=abs(l)+abs(r)+abs(b)+abs(t),x=a.x+r-l,y=a.y+t-b;
  if(v>maxv||x<1||x>7||y<1||y>14||l>=a.x||l+x<=0||b>=a.y||b+y<=0)continue;
  for(int d=0;d<=min(4-a.d,maxv-v);d++)for(int j:at[x][y][d]){
   if(i==j&&!l&&!b)continue;
   auto &h=ls[j]; if(a.n+h.n>121)continue;
   if(3*(a.d+d)+abs(a.ar-h.ar)+1>16)continue;
   V u=translate(h.k,l,b);u.insert(u.end(),a.k.begin(),a.k.end());u=hull(u);
   int ar=area2(u);
   if(3*(a.d+d)+2*ar-a.ar-h.ar>16)continue;
   int f=ar-a.ar+mix2(a.k,u)-a.ar,g=ar-h.ar+mix2(h.k,u)-h.ar;
   assert(f>=0&&g>=0&&f+g>=3*v);
   if(3*(a.d+d)+f+g<=16)edges[i].push_back({j,l,b,v,f,g,u});
  }
 }
}
long long nodes=0,found=0;
struct Rec{int i,x,y,q;};
vector<Rec> path;
void emit(int n,int cost){
 V u[2][32];
 int z=0,loX=99,loY=99,hiX=-99,hiY=-99;
 for(auto [i,x,y,q]:path){
  auto &a=ls[i];
  for(auto [l,b]:a.pts){
   l+=x;b+=y;
   u[0][l+6].emplace_back(b,z); u[0][l+6].emplace_back(b,z+q-1);
   u[1][b+6].emplace_back(l,z); u[1][b+6].emplace_back(l,z+q-1);
   loX=min(l,loX);loY=min(b,loY);hiX=max(l,hiX);hiY=max(b,hiY);
  }
  z+=q;
 }
 if(hiX==loX||hiY==loY||hiX-loX>hiY-loY)return;
 for(int j:{0,1}){
  int tot=0;
  for(auto &v:u[j])if(!v.empty()){
   int mi1=999,ma1=-999,mi2=999,ma2=-999;
   for(auto [l,b]:v)mi1=min(mi1,l),ma1=max(ma1,l),mi2=min(mi2,b),ma2=max(ma2,b);
   tot+=area2(hull(v))+2*(ma1-mi1+ma2-mi2+1);
  }
  if(tot>2*119+4)return;
 }
 found++;cout<<n<<' '<<cost<<' '<<path.size();
 for(auto [i,x,y,q]:path){auto &a=ls[i];cout<<' '<<q<<' '<<a.q.size();for(auto [s,t]:a.q)cout<<' '<<s+x<<' '<<t+y;}
 cout<<'\n';
}
void dfs(int i,int x,int y,int left,int bot,int right,int top,int n,int z,int cost,int vused,const V&A,int f0){
 nodes++;auto&a=ls[i];
 int minH=max({5,right-left,top-bot});
 if(n+a.n>121||cost+3*a.d+f0>16)return;
 path.push_back({i,x,y,0});
 for(int q=max(1,(119-n+a.n-1)/a.n);n+q*a.n<=121;q++){
  int tot=n+q*a.n,mc=cost+q*(3*a.d+f0)+6*(tot-119);
  if(z+q>=minH&&mc<=16){path.back().q=q;emit(tot,mc);}
 }
 for(auto &e:edges[i]){
  auto &h=ls[e.j];
  if(vused+e.v+a.d+h.d>5||n+a.n+h.n>121||cost+3*(a.d+h.d)+max(f0,e.f)+e.g>16)continue;
  int nx=x+e.l,ny=y+e.b,ll=min(nx,left),bb=min(ny,bot),rr=max(nx+h.x,right),tt=max(ny+h.y,top);
  if(rr-ll>7||tt-bb>14)continue;
  int w=3*a.d+(area2(A)-a.ar)+(area2(e.u)-a.ar)+(mix2(A,e.u)-a.ar);
  assert(w>=3*a.d+max(f0,e.f));
  V u=translate(e.u,-e.l,-e.b);
  for(int q=1;n+q*a.n+h.n<=121&&cost+q*w+e.g+3*h.d<=16;q++){
   path.back().q=q;
   dfs(e.j,nx,ny,ll,bb,rr,tt,n+q*a.n,z+q,cost+q*w,vused+e.v+q*a.d,u,e.g);
  }
 }
 path.pop_back();
}
int main(){
 gen({},0);
 for(int x=1;x<=7;x++)for(int y=1;y<=14;y++)make(x,y,0,0);
 cerr<<ls.size()<<" layers\n";edges.resize(ls.size());int sum=0;
 for(int i=0;i<(int)ls.size();i++)build(i),sum+=edges[i].size();
 cerr<<sum<<" edges\n";
 for(int i=0;i<(int)ls.size();i++){auto&a=ls[i];dfs(i,0,0,0,0,a.x,a.y,0,0,0,0,a.k,0);}
 cerr<<nodes<<" nodes, "<<found<<" hits\n";
}
