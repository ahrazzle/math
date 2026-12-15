"""Query the proposed full 3D spectrum and materialize connected examples.

Run with Python 3.9+ and assertions enabled. See README.md for proof status.
All coordinates specify lower corners of unit lattice cubes.
"""
import argparse
from collections import deque
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
import json
from math import gcd
from pathlib import Path
import sys

BASE = Path(__file__).resolve().parent/"results"
for folder in ("small-spectrum","from-twenty","upper-spectrum"):
    sys.path.insert(0, str(BASE/folder/"checks"))
import witnesses as low
import finite
import trees


@lru_cache(None)
def small():
    initial = BASE/"small-spectrum"/"checks"/"small.json"
    return {r["n"]:{int(k):v for k,v in r["witnesses"].items()}
            for r in json.loads(initial.read_text())}


def maximum(n):
    if n<1:
        raise ValueError("positive cell count required")
    return finite.top(n)-6*n


def occurs(n,m):
    if not 0<=m<=maximum(n):
        return False
    if n<12:
        return m in small()[n]
    return m>=20 or low.criterion(n,m)


def missing(n):
    return [m for m in range(1+min(maximum(n),19 if n>=12 else 135))
            if not occurs(n,m)]


@lru_cache(None)
def cap_table():
    def cost(a,b,c,d):
        pairs = max(a,b)+max(c,d)+max(a,c)+max(b,d)
        return max(a+d,b+c)+6*max(a,b,c,d)-5*(a+b+c+d)+3*pairs
    reps = {(cost(*p),sum(p)):p for p in product(range(5),repeat=4)
            if min(p)==0 and sum(p)<=9}
    entries = {}
    for (d,i),u in reps.items():
        for (e,l),v in reps.items():
            w = i+l
            for r in [20,22,23,24,25,27]:
                k,rem = divmod(r-d-e,6)
                if not rem and k>=0 and 3*w+k<=27:
                    entries[r,(w-k)%4] = u,v,k
    assert len(entries)==24
    return entries


def cap_cells(n,m):
    if m==21:
        return low.planar(n,m)
    r = 20+(m-20)%6
    if r==21:
        r = 27
    j = (m-r)//6
    u,v,k = cap_table()[r,(n+j)%4]
    H = (n+j+k-sum(u)-sum(v))//4
    assert H>=2
    cells = {(0,0,z) for z in range(H)}
    for i,(x,y) in enumerate(product(range(2),repeat=2)):
        cells.update((x,y,z) for z in range(-u[i],1))
        cells.update((x,y,z) for z in range(H-1,H+v[i]))
    assert len(cells)<=n
    for x,y in [(0,1),(1,0),(1,1)]:
        for z in range(1,H-1):
            if len(cells)==n:
                return cells
            cells.add((x,y,z))
    return cells


def planes(pts):
    """Oriented closed halfspaces of a full-dimensional path hull."""
    out = set()
    for a,b,c in combinations(pts,3):
        x,y,z = (v-u for u,v in zip(a,b))
        r,s,t = (v-u for u,v in zip(a,c))
        normal = y*t-z*s,z*r-x*t,x*s-y*r
        den = gcd(*normal)
        if not den:
            continue
        v = tuple(w//den for w in normal)
        d = finite.dot(v,a)
        vals = [finite.dot(v,p) for p in pts]
        if max(vals)==d:
            out.add((*v,d))
        elif min(vals)==d:
            out.add(tuple(-w for w in (*v,d)))
    assert len(out)>=4
    return sorted(out)


def grow(paths,n,T):
    """Keep the path endpoints, adding only adjacent sites inside their hull."""
    assert trees.measure(paths)==T
    cells = trees.cells(paths)
    if len(cells)==n:
        return cells
    bounds = planes(sorted({p for path in paths for p in path}))
    frontier = deque(sorted(cells))
    while len(cells)<n:
        assert frontier, (paths,n,T)
        p = frontier.popleft()
        for i,j in product(range(3),(-1,1)):
            q = p[:i]+(p[i]+j,)+p[i+1:]
            if q not in cells and all(a*q[0]+b*q[1]+c*q[2]<=d for a,b,c,d in bounds):
                cells.add(q)
                frontier.append(q)
                if len(cells)==n:
                    break
    return cells


def parameters(n,T):
    # Least generator size reaching the target sixfold volume.
    lo,hi = 7,n
    while lo<hi:
        mid = (lo+hi)//2
        if finite.top(mid)>=T:
            hi = mid
        else:
            lo = mid+1
    if T>finite.top(74):
        q = (lo+9)//3
        for B in (q,q-1,q+1):
            for shift in (0,3):
                A = (lo+8-B)//2-shift
                yield lo,A-3,B-3,lo+8-A-B-3
    else:
        for s in range(lo,min(n,74)+1):
            for a in range(2,s-3):
                for c in range(2,s-a-1):
                    yield s,a,s-1-a-c,c


def paths_for(n,T):
    for s,a,b,c in parameters(n,T):
        g = (a+3)*(b+3)*(c+3)-3*s-18-T
        if g<0:
            continue
        if g<=2:
            if g and (b<2 or c<3 or (a-1)*(b-1)*(c-2)<2):
                continue
            L = min(a-3,b-2,c-3)
            if n<=max(s,(L+1)*(L+2)*(L+3)//6):
                return trees.arms(a,b,c) if g==0 else trees.cyclic(a,b,c,g)
        else:
            k,t = divmod(g-3,b+3)
            if k>(a-1)*(c-1)//a or t>b:
                continue
            p,d = a-1,c-1
            extra = (p*d+p+1+gcd(a,d))//2+1-(a+c)
            if n<=s+max(0,extra) or n<=finite.reach(a,b,c):
                return trees.step(a,b,c,k,t)
    raise AssertionError((n,T))


@lru_cache(None)
def residual():
    data = BASE/"from-twenty"/"checks"/"witnesses.json"
    return {(n,m):pts for n,m,pts in json.loads(data.read_text())}


def witness(n,m):
    if not occurs(n,m):
        return None
    T = m+6*n
    paths = None
    if n<12:
        cells = set(map(tuple,small()[n][m]))
    elif m<=19:
        cells = low.realize(n,m)
    elif T<=24*n-282:
        cells = cap_cells(n,m)
    elif T<=finite.top(74) and (n,m) in residual():
        cells = set(map(tuple,residual()[n,m]))
    else:
        paths = paths_for(n,T)
        cells = grow(paths,n,T)
    if paths:
        assert len(cells)==n and low.connected(cells)
    else:
        low.check(cells,n,m)
    return dict(cells=sorted(cells),**({"paths":paths} if paths else {}))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n",type=int,help="positive number of cells")
    parser.add_argument("m",type=int,nargs="?",help="sixfold volume excess")
    parser.add_argument("--cells",action="store_true",help="include verified lower corners")
    args = parser.parse_args()
    n,m = args.n,args.m
    if n<1 or (args.cells and m is None):
        parser.error("use n >= 1 and supply m for --cells")
    result = dict(n=n,maximum_excess=maximum(n),status="research draft")
    if m is None:
        result.update(missing=missing(n))
    else:
        result.update(m=m,hull_volume=str(n+Fraction(m,6)),attainable=occurs(n,m))
        if args.cells and result["attainable"]:
            result.update(witness(n,m))
    print(json.dumps(result))


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Python assertions required")
    main()
