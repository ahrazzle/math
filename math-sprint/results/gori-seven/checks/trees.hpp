#pragma once
#include <cstdlib>
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using Graph = vector<vector<int>>;
using Face = array<int,3>;
using Form = array<int,35>;
using Tree = array<int,8>;
using Shell = vector<int>;

string rooted(const Graph &g, int i, int parent=-1) {
    vector<string> children;
    for (int j:g[i]) if(j!=parent) children.push_back(rooted(g,j,i));
    sort(children.begin(),children.end());
    string code="(";
    for(auto &c:children) code+=c;
    return code+")";
}

void paths(const Graph &g, int i, int parent, Tree &out, int &k) {
    for(int j:g[i]) if(j!=parent) {
        out[j]=out[i]|(1<<k++);
        paths(g,j,i,out,k);
    }
}

vector<Tree> trees() {
    map<string,Graph> cur;
    cur["()"]=Graph(1);
    for(int n=1;n<8;n++) {
        map<string,Graph> next;
        for(auto &entry:cur) for(int i=0;i<n;i++) {
            auto g=entry.second;
            g.emplace_back(1,i);
            g[i].push_back(n);
            string code=rooted(g,0);
            for(int j=1;j<=n;j++) code=min(code,rooted(g,j));
            next[code]=g;
        }
        cur.swap(next);
    }
    vector<Tree> result;
    for(auto &entry:cur) {
        auto &g=entry.second;
        Tree p{};
        if(all_of(g.begin(),g.end(),[](const auto &row){return row.size()<=2;})){
            for(int i=0;i<8;i++) p[i]=(1<<i)-1;
        } else {
            int k=0;
            paths(g,0,-1,p,k);
            assert(k==7);
        }
        result.push_back(p);
    }
    return result;
}

Shell normalize(Shell f) {
    sort(f.begin(),f.end(),[](int a,int b){return abs(a)<abs(b);});
    if(f[0]<0) for(int &v:f) v=-v;
    return f;
}

