"""Construct witnesses, and independently compute hull volumes with integers."""
from itertools import combinations, product
from math import gcd
import argparse
import json
from cover import max_t, threshold, bands


def cyclic(a,b,c,g):
    assert g in (1,2) and c>g and min(a,b)>=2 and (a-1)*(b-1)*(c-g)>=g
    x,y,z = 1,1,g
    return [[(0,0,0),(x,0,0),(x,y-b,0)],
            [(0,0,0),(0,y,0),(0,y,z-c)],
            [(0,0,0),(0,0,z),(x-a,0,z)]]


def step(a,b,c,k,t):
    assert 0<=k<=(a-1)*(c-1)//a and 0<=t<=b
    p,h = a-1,k or c-1
    return [[(0,0,0),(p,0,0),(p,0,h),(a,0,h),(a,0,c-1)],
            [(0,-t,0),(0,b-t,0),(0,b-t,-1)]]


def arms(a,b,c):
    return [[(0,0,0),p] for p in [(a,0,0),(0,b,0),(0,0,c)]]


def witness(n,m):
    T = m+9*(n+2)
    gap = max_t(n)-T
    v,r = divmod(n-1,3)
    a,c,b = sorted([v]*(3-r)+[v+1]*r)
    if n>=9 and 0<=gap<=b+3:
        if not gap:
            return arms(a,b,c)
        if gap<=2:
            return cyclic(a,b,c,gap)
        return step(a,b,c,0,gap-3)
    if n<144 or not threshold(n)<=m<=max_t(n)-9*(n+2):
        raise ValueError("outside the two intervals of Theorem 1")
    for L,H,B in bands(n):
        if not L<=T<=H:
            continue
        b = B-3
        S = n-1-b
        if H-T in (1,2):
            return cyclic(S//2,b,S-S//2,H-T)
        if (-T)%B in (1,2):
            continue
        for a in range(S//2,1,-1):
            c = S-a
            g = (a+3)*B*(c+3)-T
            if g==0:
                return arms(a,b,c)
            if g>=3:
                k,t = divmod(g-3,B)
                if k<=(a-1)*(c-1)//a:
                    return step(a,b,c,k,t)
    raise AssertionError((n,m))


def cells(paths):
    out = set()
    for path in paths:
        for p,q in zip(path,path[1:]):
            delta = [j-i for i,j in zip(p,q)]
            assert sum(d!=0 for d in delta)<=1
            out.update(tuple(i+k*((d>0)-(d<0)) for i,d in zip(p,delta))
                       for k in range(sum(map(abs,delta))+1))
    return out


def area2(pts):
    def chain(seq):
        out = []
        for x,y in seq:
            while len(out)>=2:
                a,b = out[-2]
                c,d = out[-1]
                if (c-a)*(y-b)>(d-b)*(x-a):
                    break
                out.pop()
            out.append((x,y))
        return out[:-1]
    p = sorted(set(pts))
    p = chain(p)+chain(reversed(p))
    return sum(a*d-b*c for (a,b),(c,d) in zip(p,p[1:]+p[:1]))


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def measure(paths):
    # Extreme points of a lattice path occur among the listed endpoints.
    # Enumerate each supporting plane once, then sum signed pyramid volumes.
    pts = sorted({p for path in paths for p in path})
    total = 0
    used = set()
    for a,b,c in combinations(pts,3):
        x,y,z = (v-u for u,v in zip(a,b))
        r,s,t = (v-u for u,v in zip(a,c))
        n = (y*t-z*s,z*r-x*t,x*s-y*r)
        g = gcd(*n)
        if g==0:
            continue
        n = tuple(v//g for v in n)
        d = dot(n,a)
        if d==0:
            continue
        ds = [dot(n,p)-d for p in pts]
        if min(ds)<0<max(ds):
            continue
        if max(ds)>0:
            d,n = -d,tuple(-v for v in n)
        if (n,d) in used:
            continue
        used.add((n,d))
        j = next(i for i,v in enumerate(n) if v)
        face2 = area2(p[:j]+p[j+1:] for p,k in zip(pts,ds) if k==0)
        assert (face2*d)%abs(n[j])==0
        total += face2*d//abs(n[j])
    for j in range(3):
        total += 3*area2(p[:j]+p[j+1:] for p in pts)
    return total + 6*(1+sum(max(col)-min(col) for col in zip(*pts)))


def test():
    totals = {"staircase":0,"cyclic":0,"witness":0}
    for a,b,c in product(range(2,8),range(1,8),range(2,8)):
        n = a+b+c+1
        maximum = (a+3)*(b+3)*(c+3)-9*(n+2)
        for k in range((a-1)*(c-1)//a+1):
            for t in range(b+1):
                p = step(a,b,c,k,t)
                assert len(cells(p))==n
                assert measure(p)-6*n==maximum-k*(b+3)-3-t,(a,b,c,k,t)
                totals["staircase"] += 1
        for g in (1,2):
            if (a-1)*(b-1)*(c-g)>=g:
                p = cyclic(a,b,c,g)
                assert len(cells(p))==n and measure(p)-6*n==maximum-g
                totals["cyclic"] += 1
    for n in list(range(9,40))+[144,145,230,511,512,513,1024,4096]:
        M = max_t(n)-9*(n+2)
        samples = {M-i for i in range((n+1)//3+4)} if n<40 else {
            threshold(n),M,M-1,M-2, M-3, M-100,(M+threshold(n))//2}
        for m in sorted(samples):
            p = witness(n,m)
            assert len(cells(p))==n and measure(p)-6*n==m,(n,m)
            totals["witness"] += 1
    print(json.dumps(totals,indent=2))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("assertions required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("values",type=int,nargs="*",help="n m, or omit to run checks")
    args = parser.parse_args()
    if not args.values:
        test()
    elif len(args.values)==2:
        n,m = args.values
        p = witness(n,m)
        C = cells(p)
        assert len(C)==n and measure(p)-6*n==m
        print(json.dumps(dict(n=n,m=m,six_volume=measure(p),paths=p,cells=sorted(C))))
    else:
        parser.error("supply both n and m")
