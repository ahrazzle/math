"""Regenerate the seven-step certificate, using integer arithmetic only."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import isqrt
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import json

I = tuple(range(7))
V = tuple(range(8))
TRI = tuple(combinations(I,3))
QUAD = tuple(combinations(V,4))


def parity(p):
    return (-1)**sum(i>j for k,i in enumerate(p) for j in p[k+1:])


def sign(x):
    return (x>0)-(x<0)


def dot(v,w):
    return sum(x*y for x,y in zip(v,w))


def norm(v):
    return dot(v,v)


def decode(x):
    t = abs(x)
    assert 0<=t//64<t//8%8<t%8<8
    return (t//64,t//8%8,t%8),sign(x)


def minor(x,y,z):
    return tuple(x[i]*(y[j]*z[k]-y[k]*z[j])+x[j]*(y[k]*z[i]-y[i]*z[k])+
                 x[k]*(y[i]*z[j]-y[j]*z[i]) for i,j,k in TRI)


@lru_cache(None)
def determinants(path):
    points = [tuple((p>>j)&1 for j in I) for p in path]
    faces = {f:minor(*(points[i] for i in f)) for f in combinations(V,3)}
    tets = []
    for q in QUAD:
        tets.append(minor(*(tuple(a-b for a,b in zip(points[i],points[q[0]]))
                             for i in q[1:])))
    return faces,tets,[norm(t) for t in tets]


def relations():
    for i,j in combinations(V,2):
        for a,b,c,d in combinations([k for k in V if k not in (i,j)],4):
            row = []
            for x,y,z,w in ((a,b,c,d),(a,c,d,b),(a,d,b,c)):
                p,q = (i,j,x,y),(i,j,z,w)
                row.append((QUAD.index(tuple(sorted(p))),QUAD.index(tuple(sorted(q))),
                            parity(p)*parity(q)))
            yield row


RELATIONS = tuple(relations())


def exclude(signs,pairs,rows=RELATIONS):
    # signs are requirements on a putative failure. Infer additional signs
    # until there is a contradiction or a full round makes no progress.
    while True:
        before = signs.count(0)
        for i,j,x,y in pairs:
            if signs[i]==x and signs[j]==y:
                return True
            if signs[i]==x:
                signs[j] = -y
            if signs[j]==y:
                signs[i] = -x
        for row in rows:
            vals = [signs[i]*signs[j]*s for i,j,s in row]
            total = sum(vals)
            if abs(total)==3:
                return True
            if abs(total)==2:
                i,j,s = row[vals.index(0)]
                if signs[i]:
                    signs[j] = -sign(total)*s*signs[i]
                elif signs[j]:
                    signs[i] = -sign(total)*s*signs[j]
        if signs.count(0)==before:
            return False


def nonternary(C,N,surface,tets,weights,quads=QUAD,rows=RELATIONS):
    # Suppose no available nonnegative correction attains norm squared <=30.
    signs = [0]*len(quads)
    for f,s in surface:
        for v in V:
            if v in f:
                continue
            q = (v,)+f
            j = quads.index(tuple(sorted(q)))
            val = parity(q)*s
            assert signs[j] in (0,val)
            signs[j] = val
    b = [dot(C,t) for t in tets]
    for j,(x,w) in enumerate(zip(b,weights)):
        assert w>0
        if x*x >= (N-30)*w:
            if signs[j]==-sign(x):
                return "single_forced_by_facet"
            signs[j] = sign(x)
    if exclude(signs,(),rows):
        return "single_via_relations"
    pairs = []
    for i,j in combinations(range(len(quads)),2):
        a,d = weights[i],weights[j]
        r = dot(tets[i],tets[j])
        denom = a*d-r*r
        if denom<=0:
            continue
        u,v = r*b[j]-d*b[i],r*b[i]-a*b[j]
        if u and v and -u*b[i]-v*b[j]>=(N-30)*denom:
            pairs.append((i,j,sign(u),sign(v)))
    assert exclude(signs,pairs,rows), (C,surface)
    return "pair_via_relations"


def perpendicular(x,y):
    return tuple(a*norm(y)-b*dot(x,y) for a,b in zip(x,y))


def ortho(B):
    x,y,z = B
    y = perpendicular(y,x)
    z = perpendicular(perpendicular(z,x),y)
    return (x,y,z)


def normalize(x):
    d = isqrt(norm(x))
    return tuple((1000000*i+d//2)//d for i in x)


def contractions(C,B):
    out = []
    for u in range(3):
        a,b = B[(u+1)%3],B[(u+2)%3]
        v = [0]*7
        for (i,j,k),x in zip(TRI,C):
            for p,q,r in ((i,j,k),(j,k,i),(k,i,j)):
                v[p] += x*(a[q]*b[r]-a[r]*b[q])
        out.append(tuple(v))
    return out


def ternary(C,N):
    if len(set(C))==1:
        assert N==35
        return "ordered"
    # Search for a certificate near the regular heptagon. Only the three
    # inequalities in the if statement are needed to verify it.
    B = [(1000,)*7,(1000,623,-223,-901,-901,-223,623),(0,782,975,434,-434,-975,-782)]
    for step in range(40):
        U = ortho(B)
        v = contractions(C,U)
        d = norm(U[0])*norm(U[1])*norm(U[2])
        t = dot(v[0],U[0])
        a = t*t
        s = sum(norm(x)*norm(y) for x,y in zip(U,v))-3*a
        assert d>0 and s>=0
        if 10000*a<=547**2*d and 1000000*s<=7**2*d and 30000*(N*d-a-s)<=547**2*d:
            return "plane"
        B = [normalize(tuple(t*b+norm(y)*z for b,z in zip(y,x))) for x,y in zip(v,U)]
    raise AssertionError((C,a/d,s/d))


def inspect(data):
    counts = Counter()
    sizes = {}
    trees = 0
    hist = Counter()
    for line in data.splitlines():
        tag,*nums = line.split()
        vals = tuple(map(int,nums))
        if tag=="trees":
            trees, = vals
        elif tag=="surfaces":
            n,num = vals
            sizes[n] = num
        else:
            assert tag=="large"
            N,path,C = vals[0],vals[1:9],vals[9:44]
            surface = list(map(decode,vals[44:]))
            hist[N] += 1
            faces,tets,weights = determinants(path)
            assert N==norm(C)>30
            assert all(C[j]==sum(s*faces[f][j] for f,s in surface) for j in range(35))
            if max(map(abs,C))>1:
                kind = nonternary(C,N,surface,tets,weights)
            else:
                kind = ternary(C,N)
            counts[kind] += 1
    assert trees==23 and sizes=={4:70,5:560,6:5460,7:45696,8:223440}
    pairs = trees*sum(sizes.values())
    return dict(trees=trees,surfaces=sizes,pairs=pairs,small=pairs-sum(hist.values()),
                large=dict(sorted(hist.items())),bounds=dict(sorted(counts.items())))


def main():
    with TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/"boundaries")
        source = Path(__file__).with_name("boundaries.cpp")
        run(["g++","-std=c++17","-O3","-D_GLIBCXX_ASSERTIONS",str(source),"-o",exe],check=True)
        return inspect(run([exe],check=True,capture_output=True,text=True).stdout)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    print(json.dumps(main(),indent=2))
