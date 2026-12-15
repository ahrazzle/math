// Four-dimensional hulls by complementary minors. See Section 11.
#include "trees.hpp"

using Side=array<int,4>;

int signperm(Side &s){
    int z=1;
    for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)if(s[i]>s[j]){
        z=-z;swap(s[i],s[j]);
    }
    return z;
}
Side decode4(int x){int t=abs(x); return {t/512,t/64%8,t/8%8,t%8};}
int encode4(Side s){int z=signperm(s);return z*(512*s[0]+64*s[1]+8*s[2]+s[3]);}

struct Quad{
    int facet,base[4],tri[4],mask;
};
vector<Quad> quads;
int tris[8][8][8],num;
vector<array<int,4>> tests[36];
int signs[57]={};
set<Shell> shells;
int tested=0,kept=0;
// With vector 7 fixed, assign signs to triples of 0 through 6.
// Each quadruple is tested as soon as all its signs are known.
void list_gale(int n) {
    if(n<35) {
        for(int s:{1,-1}){
            signs[n]=s;
            bool ok=true;
            for(auto a:tests[n]) {
                int changes=0;
                for(int k=0;k<3;k++)changes+=signs[a[k]]!=signs[a[k+1]];
                if(changes>=2) {ok=false;break;}
            }
            if(ok)list_gale(n+1);
        }
        return;
    }
    tested++;
    // Every circuit has exactly two complementary choices of the four
    // reorientations that make it positive. Use these as bit patterns.
    Shell trials[128];
    int covered[128]={};
    for(auto &q:quads){
        int mask=0,k=0;
        for(int j=0;j<8;j++) if(q.mask>>j&1) {
            if(q.base[k]*signs[q.tri[k]]<0)mask|=1<<j;
            k++;
        }
        for(int t:{mask,mask^q.mask}) {
            if(t>>7) continue;
            int s=(__builtin_popcount(t)%2?-1:1)*(t==mask?1:-1);
            int freebits=127&~q.mask;
            int x=freebits;
            while(true) {
                trials[t|x].push_back(s*q.facet);
                covered[t|x]|=q.mask;
                if(!x)break;
                x=(x-1)&freebits;
            }
        }
    }
    for(int i=0;i<128;i++)if(covered[i]==255){
        ++kept;
        shells.insert(normalize(trials[i]));
    }
}

void generate(){
    for(int l=0;l<8;l++)for(int i=0;i<l;i++)for(int j=i+1;j<l;j++)
        tris[i][j][l]=num++;
    for(int i=35;i<num;i++)signs[i]=1;
    for(int a=0;a<8;a++)for(int b=a+1;b<8;b++)for(int c=b+1;c<8;c++)for(int d=c+1;d<8;d++){
        Side Q={a,b,c,d};
        Quad q{};
        Side f{};
        int m=0;
        for(int x:Q)q.mask|=1<<x;
        for(int x=0;x<8;x++)if(!(q.mask>>x&1))f[m++]=x;
        q.facet=encode4(f);
        for(int i=0;i<4;i++){
            vector<int> h;
            for(int v:Q)if(v!=Q[i])h.push_back(v);
            vector<int> p={Q[i],f[0],f[1],f[2],f[3],h[0],h[1],h[2]};
            int s=1;
            for(int u=0;u<8;u++)for(int v=0;v<u;v++)if(p[v]>p[u])s=-s;
            q.base[i]=s;
            q.tri[i]=tris[h[0]][h[1]][h[2]];
        }
        quads.push_back(q);
        if(d<7)tests[*max_element(q.tri,q.tri+4)].push_back({q.tri[3],q.tri[2],q.tri[1],q.tri[0]});
    }
    list_gale(0);
    cerr<<"tested "<<tested<<" kept "<<kept<<" types "<<shells.size()<<endl;
    assert(tested==24698 && kept==2445102 && shells.size()==18551);
    // Orbit closure under the adjacent transpositions of labels.
    vector<const Shell*> todo;
    for(auto &s:shells) todo.push_back(&s);
    for(size_t k=0;k<todo.size();k++) {
        for(int i=0;i<7;i++){
            Shell f;
            for(int y:*todo[k]){
                Side d=decode4(y);
                for(int &x:d)if(x==i||x==i+1)x=2*i+1-x;
                f.push_back((y<0?-1:1)*encode4(d));
            }
            auto p=shells.insert(normalize(f));
            if(p.second)todo.push_back(&*p.first);
        }
    }
    cerr<<"labelled "<<shells.size()<<endl;
    map<int,int> cnt;
    for(auto &s:shells){
        int mask=0;map<int,int>bdry;
        for(int f:s){
            Side x=decode4(f);int a=0;
            for(int i:x)a|=1<<i;
            mask|=a;
            for(int i=0;i<4;i++) bdry[a^(1<<x[i])]+=(i%2?1:-1)*(f<0?-1:1);
        }
        for(auto z:bdry)assert(z.second==0);
        cnt[__builtin_popcount(mask)]++;
    }
    for(auto p:cnt)cout<<"surfaces "<<p.first<<" "<<p.second<<endl;
}
int bit(int x,int i){return (x>>i)&1;}
int det3(int x,int y,int z,int i,int j,int k) {
    auto det2=[&](int a,int b){return bit(y,a)*bit(z,b)-bit(y,b)*bit(z,a);};
    return bit(x,i)*det2(j,k)+bit(x,j)*det2(k,i)+bit(x,k)*det2(i,j);
}
Form wedge(int x,int y,int z,int w){
    Form a{};int m=0;
    for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)for(int k=j+1;k<7;k++)for(int l=k+1;l<7;l++)
       a[m++]=bit(x,i)*det3(y,z,w,j,k,l)-bit(x,j)*det3(y,z,w,i,k,l)
             +bit(x,k)*det3(y,z,w,i,j,l)-bit(x,l)*det3(y,z,w,i,j,k);
    return a;
}
int main(){
    auto shapes=trees();
    cout<<"trees "<<shapes.size()<<endl;
    generate();

    for(auto &p:shapes) {
        vector<Form> tab(4096);
        for(auto &q:quads) {
            auto [i,j,k,l]=decode4(q.facet);
            tab[q.facet]=wedge(p[i],p[j],p[k],p[l]);
        }
        for(auto &s:shells) {
            Form v{};
            for(int x:s) {
                int sign=x<0?-1:1;
                auto &f=tab[abs(x)];
                for(int j=0;j<35;j++) v[j]+=sign*f[j];
            }
            int N=0;
            for(int c:v) N+=c*c;

            if(N<=30) continue;
            cout<<"large "<<N;
            for(int x:p) cout<<" "<<x;
            for(int x:v) cout<<" "<<x;
            for(int x:s) cout<<" "<<x;
            cout<<'\n';
        }
    }

}

