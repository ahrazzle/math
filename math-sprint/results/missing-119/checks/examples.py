"""Exact positive witnesses for m=16. No floating-point geometry or dependencies."""
from collections import Counter
from itertools import combinations, product
from math import gcd, isqrt
import argparse
import json


def factors(n):
    for k in range(2, isqrt(n)+1):
        if n % k == 0:
            return k, n//k
    return None


def prime_triple(n):
    vals = []
    for t,d in [(3,2),(5,4),(4,3)]:
        p,r = divmod(n+t,d)
        if r or p < 2 or factors(p):
            return None
        vals.append(p)
    return vals


def box(a,b,h):
    return set(product(range(a), range(b), range(h)))


def witness(n):
    if n < 12:
        raise ValueError("the statement starts at 12")
    if n % 2 == 0:
        top = (3,1,0,0) if n%4 == 0 else (2,2,2,0)
        h = (n+sum(top))//4
        return "cap"+str(sum(top)), {(x,y,z) for x,y,z in box(2,2,h)
                                      if z < h-top[2*x+y]}
    pair = factors((n+3)//2)
    if pair:
        a, (b,c) = 2, pair
        assert c >= 3
        return "opposite", box(a,b,c)-{(0,0,0),(a-1,b-1,c-1),(a-1,0,1)}
    assert (n+5)%4 == 0
    pair = factors((n+5)//4)
    if pair:
        u,v = pair
        assert v >= 3
        return "clips", {(x,y,z) for x,y,z in box(2*u,v,2) if x+(1+z)*y >= 2}
    assert (n+4)%3 == 0
    pair = factors((n+4)//3)
    if pair:
        a,b = pair
        assert a >= 3
        return "tetrahedron", {p for p in box(a,b,3) if sum(p) >= 2}
    return "exception", None


def connected(cells):
    todo = set(cells)
    stack = [todo.pop()]
    while stack:
        p = stack.pop()
        for j in range(3):
            for step in (-1,1):
                q = p[:j]+(p[j]+step,)+p[j+1:]
                if q in todo:
                    todo.remove(q)
                    stack.append(q)
    return not todo


def compress(pts):
    # Discard only points strictly between two others on an axis-parallel line.
    for j in range(3):
        extreme = {}
        for p in pts:
            key = p[:j]+p[j+1:]
            lo,hi = extreme.get(key,(p,p))
            extreme[key] = min(lo,p), max(hi,p)
        pts = {p for t in extreme.values() for p in t}
    return sorted(pts)


def corners(cells):
    # Minkowski addition commutes with convex hull. After reduction use
    # actual cube corners, so the volume test uses no projection identity.
    return compress({(x+i,y+j,z+k) for x,y,z in compress(cells)
                     for i,j,k in product(range(2),repeat=3)})


# The supporting-plane calculation is adapted from checks/trees.py in
# the upper-spectrum result. Here it is applied to the entire solid.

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


def measure(pts):
    # Enumerate each supporting plane once, then sum signed pyramid volumes.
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
    return total


def check(n):
    triple = prime_triple(n)
    family,cells = witness(n)
    if triple:
        assert cells is None
        return dict(n=n, family=family, primes=triple, status="excluded by the manuscript")
    assert cells is not None and len(cells)==n and connected(cells)
    volume = measure(corners(cells))
    assert volume == 6*n+16, (n,family,volume)
    return dict(n=n,family=family,lower_corners=sorted(cells),six_volume=volume,m=16)


def end_table():
    rows = {s:set() for s in range(6)}
    count = 0
    for p in product(range(6),repeat=4):
        if min(p) or sum(p)>5:
            continue
        a,b,c,d = p
        L = sum(p)+min(a+d,b+c)+3*(min(a,b)+min(a,c)+min(b,d)+min(c,d))
        rows[sum(p)].add(L)
        count += 1
        # Realize the entire cap, measure its actual sixfold hull volume.
        cells = {(x,y,z) for x,y,z in box(2,2,7) if z < 7-p[2*x+y]}
        assert measure(corners(cells)) == 6*28-L, p
    for s in rows:
        for t in range(6-s):
            assert 14 not in {x+y for x in rows[s] for y in rows[t]}
    return dict(rows={k:sorted(v) for k,v in rows.items()},vectors=count)


def test():
    # Independent arithmetic test, enumerating divisors of the three box counts.
    def parameter(n):
        if n%2 == 0:
            return True
        for offset,scale,low in [(3,2,2),(5,2,3),(4,3,3)]:
            product,r = divmod(n+offset,scale)
            if not r and any(product%a == 0 and product//a >= 3
                              for a in range(low,isqrt(product)+1)):
                return True
        return False

    omitted = []
    for n in range(12,100001):
        missing = prime_triple(n) is not None
        assert missing != parameter(n), n
        if missing:
            omitted.append(n)
    assert omitted[:2] == [119,839]
    tests = sorted(set(range(12,257)) |
                   {m+k for m in omitted[:8] for k in range(-2,3)})
    tally = Counter(check(n)["family"] for n in tests)
    return dict(parameter_tests=[12,100000],triple_count=len(omitted),
                first_exceptions=omitted[:12],tested_sizes=len(tests),
                constructions=tally,volume_checks=len(tests)-tally["exception"],
                end_table=end_table())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run Python without optimization so assertions are active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n",nargs="?",type=int)
    args = parser.parse_args()
    print(json.dumps(check(args.n) if args.n is not None else test(),indent=2))
