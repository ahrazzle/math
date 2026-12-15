// List tree and boundary pairs whose squared coefficient norm exceeds 30.
// Vertex paths are 7-bit masks. A signed triangle is encoded by its three
// vertex labels as octal digits in increasing order, times its orientation.
#include "trees.hpp"

int face(int i,int j,int k) {
    assert(i!=j && j!=k && i!=k);
    int s=1;
    if(i>j) {swap(i,j);s=-s;}
    if(j>k) {swap(j,k);s=-s;}
    if(i>j) {swap(i,j);s=-s;}
    return s*(64*i+8*j+k);
}
Face decode(int x) {
    int u=abs(x);
    Face f={u/64,u/8%8,u%8};
    if(x<0) swap(f[1],f[2]);
    return f;
}

set<Shell> tetrahedra(){
    set<Shell> out;
    for(int i=0;i<8;i++) for(int j=i+1;j<8;j++)
    for(int k=j+1;k<8;k++) for(int l=k+1;l<8;l++)
        out.insert(normalize({face(j,k,l),-face(i,k,l),face(i,j,l),-face(i,j,k)}));
    return out;
}

set<Shell> expand(const set<Shell> &spheres) {
    set<Shell> out;
    for(auto &s:spheres) {
        bool seen[8]={};
        for(int x:s) for(int i:decode(x)) seen[i]=true;
        for(int v=0;v<8;v++) if(!seen[v]) {
            for(int x:s) {
                auto [a,b,c]=decode(x);
                Shell f;
                for(int y:s) if(y!=x) f.push_back(y);
                f.insert(f.end(),{face(a,b,v),face(b,c,v),face(c,a,v)});
                out.insert(normalize(f));
            }
            for(int i=0;i<8;i++) for(int j=i+1;j<8;j++){
                Shell f;
                int deg=0;
                for(int x:s){
                    Face d=decode(x);
                    bool found=false;
                    for(int r=0;r<3;r++){
                        int a=d[r],b=d[(r+1)%3],c=d[(r+2)%3];
                        if(min(a,b)==i && max(a,b)==j) {
                            f.push_back(face(a,v,c));
                            f.push_back(face(v,b,c));
                            found=true;
                            ++deg;
                        }
                    }
                    if(!found) f.push_back(x);
                }
                assert(deg==0 || deg==2);
                if(deg) out.insert(normalize(f));
            }
        }
    }
    return out;
}

int bit(int x,int i){return (x>>i)&1;}
Form wedge(int x,int y,int z) {
    Form r{};
    int m=0;
    for(int i=0;i<7;i++) for(int j=i+1;j<7;j++) for(int k=j+1;k<7;k++){
        auto minor=[&](int a,int b){return bit(y,a)*bit(z,b)-bit(y,b)*bit(z,a);};
        r[m++]=bit(x,i)*minor(j,k)+bit(x,j)*minor(k,i)+bit(x,k)*minor(i,j);
    }
    assert(m==35);
    return r;
}

int main(){
    auto shapes=trees();
    auto spheres=tetrahedra();
    cout<<"trees "<<shapes.size()<<'\n';
    for(int n=4;n<=8;n++){
        cout<<"surfaces "<<n<<" "<<spheres.size()<<'\n';
        for(auto &p:shapes) {
            array<Form,512> tab{};
            for(int i=0;i<8;i++) for(int j=i+1;j<8;j++) for(int k=j+1;k<8;k++)
                tab[face(i,j,k)]=wedge(p[i],p[j],p[k]);
            for(auto &s:spheres) {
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
        if(n<8) spheres=expand(spheres);
    }
}
