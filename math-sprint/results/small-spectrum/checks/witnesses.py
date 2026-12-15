"""Arithmetic classifier and explicit witnesses for 0 <= m <= 19, n >= 12."""
import argparse
from itertools import product
import json
from math import isqrt, prod
from pathlib import Path
from volume import measure


def pair(t, minimum=2):
    return any(t%i==0 for i in range(minimum,isqrt(t)+1))


def triple(t, second=2):
    i = 2
    while i**3<=t:
        if t%i==0 and pair(t//i,max(i,second)):
            return True
        i += 1
    return False


def fixed(t, a, low=2):
    return t%a==0 and pair(t//a,low)


def criterion(n,m):
    if n<12 or not 0<=m<=19:
        raise ValueError("requires n >= 12 and 0 <= m <= 19")
    if m in (1,2,4,7):
        return False
    if m%3==0:
        return m!=3 or pair(n+1)
    if m==5:
        return triple(n+1)
    if m==8:
        return n%4==1
    if m==10:
        return triple(n+2)
    if m==11:
        return triple(n+2) or fixed(n+3,2) or n%6==2
    if m==13:
        return n%4==0 or n%6==1
    if m==14:
        return (triple(n+3,3) or fixed(n+4,2) or fixed(n+4,3)
                or n%4==3 or n%9==4 or n%6==5)
    if m==16:
        return (triple(n+3) or triple(n+4) or fixed(n+5,2,3) or n%4==2)
    if m==17:
        return (n%12!=10 or n%10==4 or triple(n+3)
                or fixed(n+4,2) or fixed(n+5,3))
    assert m==19
    return (n%12!=9 or n%10==3 or n%9==3 or triple(n+4) or fixed(n+5,2))


def read():
    seeds = []
    for line in Path(__file__).with_name("seeds.txt").read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        m,a,b,h,*cuts = line.split()
        dims = tuple(int(d.rstrip("+")) for d in (a,b,h))
        variable = tuple(d.endswith("+") for d in (a,b,h))
        excluded = {tuple(map(int,c)) for c in cuts}
        assert len(excluded)==len(cuts)
        for j,r in enumerate(dims):
            assert all(0<=p[j]<r for p in excluded)
            if variable[j]:
                assert len({p[j] for p in excluded})<r
        seeds.append((int(m),dims,variable,excluded))
    return seeds


SEEDS = read()


def divisors(n):
    for d in range(1,isqrt(n)+1):
        if n%d==0:
            yield d
            if d*d!=n:
                yield n//d


def options(t, dims, variable):
    if len(dims)==1:
        if t==dims[0] or (variable[0] and t>=dims[0]):
            yield (t,)
        return
    for d in (divisors(t) if variable[0] else [dims[0]]):
        if t%d==0 and d>=dims[0]:
            for v in options(t//d,dims[1:],variable[1:]):
                yield (d,)+v


def make(dims, excluded, target):
    # Insert each extra copy at a completely occupied coordinate plane.
    removed = set(excluded)
    for j,(r,s) in enumerate(zip(dims,target)):
        if r==s:
            continue
        plane = next(k for k in range(r) if all(p[j]!=k for p in removed))
        removed = {p[:j]+(p[j]+(s-r if p[j]>plane else 0),)+p[j+1:] for p in removed}
    return set(product(*map(range,target)))-removed


def planar(n,m):
    if m==0:
        return {(i,0,0) for i in range(n)}
    if m==3:
        a = next(d for d in divisors(n+1) if 1<d<n+1)
        return set(product(range(a),range((n+1)//a),(0,)))-{(0,0,0)}
    # Kurz, Part II, Section II.6, Family A.
    for a in range((n+1)//2,n-1):
        k = n-a
        j = m//3-3*a-1+2*n
        if k-1<=j<a:
            return {(x,0,0) for x in range(a)}|{(x,1,0) for x in range(k-1)}|{(j,1,0)}
    raise AssertionError((n,m))


def realize(n,m):
    if not criterion(n,m):
        return None
    if m%3==0:
        return planar(n,m)
    for value,dims,variable,cuts in SEEDS:
        if m==value:
            size = next(options(n+len(cuts),dims,variable),None)
            if size:
                return make(dims,cuts,size)
    raise AssertionError((n,m))


def connected(cells):
    todo = set(cells)
    stack = [todo.pop()]
    while stack:
        p = stack.pop()
        for j in range(3):
            for dx in (-1,1):
                q = p[:j]+(p[j]+dx,)+p[j+1:]
                if q in todo:
                    todo.remove(q)
                    stack.append(q)
    return not todo


def check(cells,n,m):
    assert len(cells)==n and connected(cells), (n,m,cells)
    # Remove collinear interior points on each axis before facet enumeration.
    pts = cells
    for j in range(3):
        ends = {}
        for p in pts:
            key = p[:j]+p[j+1:]
            low,high = ends.get(key,(p,p))
            ends[key] = min(low,p),max(high,p)
        pts = {v for pair in ends.values() for v in pair}
    assert measure(sorted(pts)) == 6*n+m, (n,m,pts)


def family_sizes(dims,variable,high):
    start = dims[0]
    stop = high//prod(dims[1:]) if variable[0] else start
    for x in range(start,stop+1):
        if len(dims)==1:
            yield x
        else:
            for rest in family_sizes(dims[1:],variable[1:],high//x):
                yield x*rest


def run():
    high = 10000
    covered = set()
    for m,dims,variable,cuts in SEEDS:
        check(make(dims,cuts,dims),prod(dims)-len(cuts),m)
        larger = tuple(x+int(f) for x,f in zip(dims,variable))
        check(make(dims,cuts,larger),prod(larger)-len(cuts),m)
        for size in family_sizes(dims,variable,high+len(cuts)):
            covered.add((size-len(cuts),m))
    total = 0
    missing = {str(m):[] for m in (14,16,17,19)}
    for n in range(12,high+1):
        for m in range(20):
            ok = criterion(n,m)
            if m%3:
                assert ok==((n,m) in covered), (n,m,ok)
            if not ok and str(m) in missing and len(missing[str(m)])<8:
                missing[str(m)].append(n)
            if ok and (n<=40 or (n in [68,69,70,81,82,83,117,118,119,120]
                                    and m in (14,16,17,19))):
                check(realize(n,m),n,m)
                total += 1
    return dict(seeds=len(SEEDS), arithmetic_range=[12,high],
                additional_volume_checks=total,first_gaps=missing)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Python assertions required")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("target",type=int,nargs="*")
    args = ap.parse_args()
    if len(args.target)==0:
        report = run()
    elif len(args.target)==2:
        n,m = args.target
        cells = realize(n,m)
        report = dict(n=n,m=m)
        if cells is None:
            report["status"] = "excluded by the manuscript criterion"
        else:
            check(cells,n,m)
            report.update(six_volume=6*n+m,lower_corners=sorted(cells))
    else:
        ap.error("use no arguments or supply n m")
    print(json.dumps(report,indent=2))
