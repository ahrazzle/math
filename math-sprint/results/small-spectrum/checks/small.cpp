// Fixed polycubes with at most 11 cells. Exact integer volumes.
// Enumerate once per translation class. Measure at least once per isometry class.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;

constexpr int N=11, B=25, O=(B*B*B)/2;
using P=array<int,3>;
using Point=array<int,2>;
P points[N];
bool seen[B*B*B];
uint64_t fixedCount[N+1], measured[N+1];
map<int,vector<P>> samples[N+1];

P difference(P a, P b) {
    return {a[0]-b[0],a[1]-b[1],a[2]-b[2]};
}
P cross(P a, P b) {
    return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};
}
int dot(P a, P b) {
    return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
}
int det(Point p, Point q, Point r) {
    return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0]);
}
int projection(int n,int mask,int axis) {
    Point pts[N], h[2*N+2];
    int count=0;
    for(int i=0;i<n;i++) if((mask>>i)&1)
        pts[count++]={points[i][(axis+1)%3],points[i][(axis+2)%3]};
    sort(pts,pts+count);
    count=int(unique(pts,pts+count)-pts);
    if(count<=2) return 0;
    int size=0;
    for(int pass=0;pass<2;pass++) {
        int first=size;
        for(int i=0;i<count;i++) {
            while(size>=first+2 && det(h[size-2],h[size-1],pts[i])<=0) --size;
            h[size++]=pts[i];
        }
        --size;
        reverse(pts,pts+count);
    }
    int area=0;
    for(int i=1;i+1<size;i++) area+=det(h[0],h[i],h[i+1]);
    return area;
}

int excess(int n, P width) {
    int t=6*(1+width[0]+width[1]+width[2]-n);
    for(int k=0;k<3;k++) t+=3*projection(n,(1<<n)-1,k);
    if(width[0]==0) return t;
    // A facet containing points[0]=(0,0,0) contributes zero.
    // The other facets are oriented to have strictly positive offset.
    bool counted[1<<N]={};
    for(int i=1;i<n;i++) for(int j=i+1;j<n;j++) for(int k=j+1;k<n;k++) {
        auto normal=cross(difference(points[j],points[i]),difference(points[k],points[i]));
        int d=dot(points[i],normal);
        if(!d) continue;
        if(d<0) {
            d=-d;
            for(int &v:normal) v=-v;
        }
        int mask=0;
        for(int l=1;l<n;l++) {
            int e=dot(points[l],normal)-d;
            if(e>0) { mask=0; break; }
            if(!e) mask|=1<<l;
        }
        if(!mask || counted[mask]) continue;
        counted[mask]=true;
        int axis=0;
        while(!normal[axis]) ++axis;
        int a=projection(n,mask,axis)*d;
        assert(a%abs(normal[axis])==0);
        t+=a/abs(normal[axis]);
    }
    return t;
}

struct Bounds {
    P lo{},hi{},sum{};
    void add(P p) {
        for(int j=0;j<3;j++) {
            lo[j]=min(lo[j],p[j]);
            hi[j]=max(hi[j],p[j]);
            sum[j]+=p[j];
        }
    }
    void record(int n) const {
        ++fixedCount[n];
        P width=difference(hi,lo);
        if(width[0]>width[1] || width[1]>width[2]) return;
        for(int j=0;j<3;j++) if(2*sum[j]>n*(lo[j]+hi[j])) return;
        // Every set can be permuted and reflected to meet these tests.
        ++measured[n];
        int m=excess(n,width);
        if(samples[n].count(m)==0) samples[n][m]=vector<P>(points,points+n);
    }
};

void extend(int n,Bounds box,const int *frontier,int size) {
    // seen marks everything discovered on this branch, including previously
    // skipped frontier choices. Trying p commits to skipping the later choices.
    while(size>0) {
        int p=frontier[--size];
        points[n]={p/(B*B)-B/2,p/B%B-B/2,p%B-B/2};
        Bounds next=box;
        next.add(points[n]);
        next.record(n+1);
        if(n+1==N) continue;
        int available[6*N+1];
        copy(frontier,frontier+size,available);
        int count=size;
        for(int step:{1,-1,B,-B,B*B,-B*B}) {
            int q=p+step;
            if(q>=O && !seen[q]) {
                seen[q]=true;
                available[count++]=q;
            }
        }
        extend(n+1,next,available,count);
        while(count>size) seen[available[--count]]=false;
    }
}

int main() {
    const int root=O;
    seen[O]=true;
    extend(0,Bounds{},&root,1);
    cout<<"[\n";
    for(int n=1;n<=N;n++) {
        cout<<"{\"n\":"<<n<<",\"fixed\":"<<fixedCount[n]<<",\"measured\":"
            <<measured[n]<<",\"witnesses\":{";
        bool initial=true;
        for(const auto &[m,set]:samples[n]) {
            if(!initial) cout<<",";
            initial=false;
            cout<<"\n\""<<m<<"\":[";
            for(int j=0;j<n;j++) {
                const auto &p=set[j];
                cout<<(j?",":"")<<"["<<p[0]<<","<<p[1]<<","<<p[2]<<"]";
            }
            cout<<"]";
        }
        cout<<"\n}}"<<(n==N?"":",")<<"\n";
    }
    cout<<"]\n";
}
