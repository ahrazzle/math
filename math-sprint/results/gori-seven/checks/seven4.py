"""Regenerate the four-dimensional certificate, using integer arithmetic only."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from seven import parity, norm, sign, nonternary, ternary, I, V, TRI
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import json

QUAD = tuple(combinations(V,5))
FOUR = tuple(combinations(I,4))


def decode(x):
    t = abs(x)
    f = (t//512,t//64%8,t//8%8,t%8)
    assert all(x<y for x,y in zip(f,f[1:]))
    return f,sign(x)


def minor(x,y,z,w):
    def det3(i,j,k):
        return y[i]*(z[j]*w[k]-z[k]*w[j])+y[j]*(z[k]*w[i]-z[i]*w[k])+y[k]*(z[i]*w[j]-z[j]*w[i])
    return tuple(x[i]*det3(j,k,l)-x[j]*det3(i,k,l)+x[k]*det3(i,j,l)-x[l]*det3(i,j,k)
                 for i,j,k,l in FOUR)


def dual(C):
    # Hodge dual followed by alternating coordinate signs, up to global sign.
    return tuple(C[FOUR.index(tuple(i for i in I if i not in f))] for f in TRI)


@lru_cache(None)
def determinants(path):
    points = [tuple((p>>j)&1 for j in I) for p in path]
    faces = {f:minor(*(points[i] for i in f)) for f in combinations(V,4)}
    tets = []
    for q in QUAD:
        tets.append(minor(*(tuple(a-b for a,b in zip(points[i],points[q[0]]))
                             for i in q[1:])))
    return faces,tets,[norm(t) for t in tets]


def relations():
    for i,j,h in combinations(V,3):
        for a,b,c,d in combinations([k for k in V if k not in (i,j,h)],4):
            row = []
            for x,y,z,w in ((a,b,c,d),(a,c,d,b),(a,d,b,c)):
                p,q = (i,j,h,x,y),(i,j,h,z,w)
                row.append((QUAD.index(tuple(sorted(p))),QUAD.index(tuple(sorted(q))),
                            parity(p)*parity(q)))
            yield row


RELATIONS = tuple(relations())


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
                kind = nonternary(C,N,surface,tets,weights,QUAD,RELATIONS)
            else:
                kind = ternary(dual(C),N)
            counts[kind] += 1
    assert trees==23 and sizes=={5:56,6:700,7:17160,8:519897}
    pairs = trees*sum(sizes.values())
    return dict(trees=trees,surfaces=sizes,pairs=pairs,small=pairs-sum(hist.values()),
                large=dict(sorted(hist.items())),bounds=dict(sorted(counts.items())))


def main():
    with TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/"boundaries")
        source = Path(__file__).with_name("gale.cpp")
        run(["g++","-std=c++17","-O3","-D_GLIBCXX_ASSERTIONS",str(source),"-o",exe],check=True)
        return inspect(run([exe],check=True,capture_output=True,text=True).stdout)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    print(json.dumps(main(),indent=2))
