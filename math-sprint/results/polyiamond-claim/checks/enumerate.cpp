// Finite base for the straight-strip induction. Compile with assertions.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;

constexpr int limit=84;
struct Point {
    int x,y;
    Point operator+(Point p)const{return {x+p.x,y+p.y};}
    Point operator-(Point p)const{return {x-p.x,y-p.y};}
    bool operator<(Point p)const{return x!=p.x ? x<p.x : y<p.y;}
    bool operator==(Point p)const{return x==p.x && y==p.y;}
};

int cross(Point u,Point v){return u.x*v.y-u.y*v.x;}
int turn(Point a,Point b,Point c){return cross(b-a,c-a);}
using Hull=vector<Point>;
Hull hull(Hull pts){
    sort(pts.begin(),pts.end());
    pts.erase(unique(pts.begin(),pts.end()),pts.end());
    Hull q;
    q.reserve(pts.size()+1);
    for(int side=0;side<2;side++){
        int start=q.size();
        for(auto p:pts){
            while((int)q.size()>=start+2 && turn(q[q.size()-2],q.back(),p)<=0)q.pop_back();
            q.push_back(p);
        }
        q.pop_back();
        reverse(pts.begin(),pts.end());
    }
    return q;
}
int area(const Hull &q){
    int z=0;
    auto a=q.back();
    for(auto b:q){z+=cross(a,b);a=b;}
    return z;
}
int gain(const Hull &q,Point p){
    int z=0;
    auto a=q.back();
    for(auto b:q){z+=max(0,-turn(a,b,p));a=b;}
    return z;
}

struct Cell{
    Point p;
    bool down;
    Point vertex(int i)const{
        // Opposite horizontal, vertical and diagonal sides, in that order.
        Point u[3]={{0,1},{1,0},{0,0}};
        return p+(down?Point{1,1}-u[i]:u[i]);
    }
    Cell next(int i)const{
        Point b[3]={{0,-1},{-1,0},{0,0}};
        return {down?p-b[i]:p+b[i],!down};
    }
};

struct Tree{
    int n=0;
    int t[limit+1][3];
    Cell c[limit+1];
    int degree(int v)const{
        return (t[v][0]>=0)+(t[v][1]>=0)+(t[v][2]>=0);
    }
    int node(Cell x){
        int v=n++;
        assert(n<=limit);
        c[v]=x;
        for(auto &i:t[v])i=-1;
        return v;
    }
    int add(int v,int i){
        assert(t[v][i]==-1);
        int w=node(c[v].next(i));
        t[v][i]=w;t[w][i]=v;return w;
    }
    void undo(int v,int i){
        n=t[v][i];t[v][i]=-1;
    }
    // Prefix code. A three-bit letter records which colored children follow.
    void write(int v,int parent,const array<int,3> &p,string &out)const{
        int bits=0;
        for(int j=0;j<3;j++)if(t[v][p[j]]>=0 && t[v][p[j]]!=parent)bits|=1<<j;
        out.push_back(char(bits));
        for(int j=0;j<3;j++)if(bits>>j&1)write(t[v][p[j]],v,p,out);
    }
    string key()const{
        if(n==1)return string(1,char(0));
        string best,code;
        code.reserve(n);
        for(int v=0;v<n;v++)if(degree(v)==1){
            int a=0;
            while(t[v][a]<0)a++;
            for(int b=0;b<3;b++)if(b!=a){
                code.clear();
                write(v,-1,{a,b,3-a-b},code);
                if(best.empty()||code<best)best=code;
            }
        }
        assert((int)best.size()==n);
        return best;
    }
    void read(int v,const string &code,int &pos){
        int bits=code.at(pos++);
        for(int i=0;i<3;i++)if(bits>>i&1)read(add(v,i),code,pos);
    }
    explicit Tree(const string &code){
        int pos=0;
        read(node({{0,0},false}),code,pos);
        assert(pos==(int)code.size()&&pos==n);
    }
    // Test the exact H words, possibly ignoring one leaf.
    bool family(int skip)const{
        auto edge=[&](int i,int j){int w=t[i][j];return w==skip?-1:w;};
        for(int v=0;v<n;v++)if(v!=skip)
        for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(a!=b){
            if(edge(v,b)!=-1)continue;
            int row[limit],k=3-a-b;
            row[0]=v;int m=1;
            while(true){
                int y=edge(row[m-1],m%2?a:b);
                if(y<0)break;
                row[m++]=y;
            }
            if(m<4)continue;
            int size=m;
            for(int j:{0,1,m-2,m-1}){
                int other=((j==0||j==m-1)?(j==0?0:m-2):(j==1?1:m-3))%2?b:a;
                int u=row[j],s=k;
                while(edge(u,s)>=0){
                    u=edge(u,s);size++;s=(s==k?other:k);
                }
            }
            if(size==n-(skip>=0))return true;
        }
        return false;
    }
    int type()const{
        if(family(-1))return 1;
        for(int v=0;v<n;v++)if(degree(v)==1 && family(v))return 2;
        return 0;
    }
    Hull geometry()const{
        Hull pts;
        for(int i=0;i<n;i++)for(int j=0;j<3;j++)pts.push_back(c[i].vertex(j));
        return hull(pts);
    }
};

using Keys=unordered_set<string>;

bool bimonotone(const Hull &K,const int counts[3]){
    int zeros=0;
    for(int j=0;j<3;j++){
        int lo=10000,hi=-10000;
        for(auto p:K){
            int z=(j==0?p.y:j==1?p.x:p.x+p.y);
            lo=min(lo,z);hi=max(hi,z);
        }
        assert(hi-lo<=counts[j]+1);
        zeros+=(hi-lo==counts[j]+1);
    }
    return zeros>=2;
}
int nearBi,nearAll,nearOther;
int potential(int n,int a,int b,int c,int imbalance){
    int x=4*(n+a*b+b*c+a*c)-(n-1)*(n-1)+1-imbalance*imbalance;
    assert(x%4==0);
    return x/4;
}
int target(int n){return (n*n+10*n+4)/12;}

void process(Tree &T, Keys buf[],int N,int &straight,int &extra,int &total){
    int n=T.n,counts[3]={},leaves=0,balance=0;
    for(int v=0;v<n;v++){
        leaves+=(T.degree(v)<=1);
        balance+=T.c[v].down?-1:1;
        for(int i=0;i<3;i++)if(T.t[v][i]>v)counts[i]++;
    }
    assert(leaves<=4);
    Hull K=T.geometry();
    int A=area(K);
    assert(A==potential(n,counts[0],counts[1],counts[2],balance));
    if(A==target(n)){
        total++;
        if(n>=13)assert(bimonotone(K,counts));
        if(n>=6){
            int kind=T.type();
            if(!kind){
                cerr<<"unclassified size "<<n<<" code ";
                for(int x:T.key())cerr<<x;
                cerr<<endl;
                abort();
            }
            straight+=kind==1;
            extra+=kind==2;
        }
    }
    if(n>=13 && A==target(n)-1){
        nearAll++;
        bool bi=bimonotone(K,counts);
        if(bi)nearBi++;
        if(!T.type()){
            if(bi){cerr<<"C-prime failure at "<<n<<endl;abort();}
            nearOther++;
        }
    }
    if(n+2>N)return;
    for(int v=0;v<n;v++)for(int i=0;i<3;i++)if(T.t[v][i]<0){
        int loss=T.degree(v)<=1;
        if(leaves+1-loss>4)continue;
        int x=T.add(v,i);
        auto p=T.c[x].vertex(i);
        auto H=K;
        H.push_back(p);
        H=hull(H);
        int next=area(H);
        for(int j=0;j<3;j++)if(j!=i){
            int k=3-i-j;
            auto b=T.c[x].next(j).vertex(j);
            if(next+gain(H,b)==A+2+counts[k]){
                T.add(x,j);
                buf[(n+2)%4].insert(T.key());
                T.undo(x,j);
            }
            if(j<k && n+3<=N && leaves+2-loss<=4){
                auto G=H;
                G.push_back(b);
                G=hull(G);
                auto q=T.c[x].next(k).vertex(k);
                int expected=potential(n+3,counts[0]+1,counts[1]+1,counts[2]+1,
                                       balance+(T.c[v].down?-1:1));
                if(area(G)+gain(G,q)==expected){
                    T.add(x,j);T.add(x,k);
                    buf[(n+3)%4].insert(T.key());
                    T.undo(x,k);T.undo(x,j);
                }
            }
        }
        T.undo(v,i);
    }
}

int main(int argc,char**argv){
    int N=argc==2?atoi(argv[1]):limit;
    assert(N>=6 && N<=limit);
    Keys buf[4];
    buf[1].insert(string(1,char(0)));
    buf[2].insert(string({char(1),char(0)}));
    for(int n=1;n<=N;n++){
        int full=0,extra=0,total=0;nearBi=nearAll=nearOther=0;
        auto &keys=buf[n%4];
        for(auto &s:keys){
            Tree t(s);
            assert(t.n==n);
            process(t,buf,N,full,extra,total);
        }
        cout<<n<<" "<<keys.size()<<" "<<total<<" "<<full<<" "<<extra<<" "<<nearBi<<" "<<nearAll<<" "<<nearOther<<endl;
        keys.clear();
    }
}

