"""Independent census and bidirectional tests for the plane correspondence."""
from collections import Counter
from itertools import product
from math import gcd, isqrt
import json
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import hexagon as hx


def all_vectors(N):
    cells = {}
    # A fixed box suffices by completing either square in the norm.
    m = isqrt(N//3)
    for t,a,b in product(range(-m,m+1),repeat=3):
        D = 3*t*t + (2*a+b)**2+3*b*b
        if 0<D<=N:
            cells.setdefault(D,set()).add((t,a,b))
    return cells


def symmetry(s):
    t,a,b = s
    return {(t,a,b),(t,b,-a-b),(t,-a-b,a),
            (-t,a+b,-b),(-t,-b,-a),(-t,-a,a+b)}


def enumerate_forms(N):
    result = {}
    for a in range(1,isqrt(N//3)+1):
        for b in range(-a,a+1):
            for c in range(a,(N+b*b)//(4*a)+1):
                if (a==c or abs(b)==a) and b<0:
                    continue
                result.setdefault(4*a*c-b*b,[]).append((a,b,c))
    return result


def census(N):
    assert len(hx.UNITS)==12
    S = all_vectors(N)
    forms = enumerate_forms(N)
    counts = Counter()
    histogram = Counter()
    for D in range(1,N+1):
        if D%4 not in (0,3) or D%9==0:
            continue
        if D%3==2:
            assert D not in S
            continue
        counts['discriminants']+=1
        assert set(hx.triples(D))==S[D]
        assert list(hx.reduced(D))==forms[D]
        counts['forms']+=len(forms[D])
        counts['imprimitive_forms']+=sum(gcd(*f)>1 for f in forms[D])
        for side in ([0] if D%3==0 else [1,2]):
            r = hx.seed(D,side)
            targets = {s for s in S[D] if (s[1]-s[2])%3==side}
            seen = set()
            for f in forms[D]:
                a,b,c = f
                mult = 2 if a==b==c else 3 if a==c and not b else 6
                arr = set(hx.encode(r,f))
                assert len(arr)==mult and not seen&arr
                seen.update(arr)
                histogram[mult]+=1
                # Two proper changes of basis with different first norms.
                for g in [(c,-b,a),(a+b+c,b+2*c,c)]:
                    assert hx.reduce_form(g)==f and set(hx.encode(r,g))==arr
                assert symmetry(min(arr))==arr
                for s in arr:
                    assert hx.decode(r,s)==f
                    assert gcd(*s)==gcd(*f)
            assert seen==targets
            counts['triples']+=len(seen)
            counts['sides']+=1
    return dict(through=N,totals=dict(counts),fiber_size={str(k):v for k,v in sorted(histogram.items())})


def seed_tests(N):
    # Every primitive seed, through a smaller cutoff.
    pairs = 0
    for D,S in all_vectors(N).items():
        if D%9==0:
            continue
        for r in S:
            if gcd(*r)!=1:
                continue
            for s in S:
                if hx.residue(r)==hx.residue(s):
                    f = hx.decode(r,s)
                    assert set(hx.encode(r,f))==symmetry(s)
                    pairs += 1
    return dict(through=N,ordered_pairs=pairs)


def cuts_test(limit):
    # Independent enumeration by cut inequalities and binomial coefficients.
    tab = {}
    for s in range(limit):
        for x in range(s+1):
            for y in range(s-x+1):
                for z in range(s-max(x,y)+1):
                    h = 3*s+3-x-y-z
                    if h>limit:
                        continue
                    n = ((s+1)*(s+2)-x*(x+1)-y*(y+1)-z*(z+1))//2
                    D = h*h-12*n+3
                    if D>0 and D%9:
                        tab.setdefault((n,h),set()).add((s,x,y,z))
    count = 0
    for (n,h),cuts in sorted(tab.items()):
        D = h*h-12*n+3
        r = hx.seed(D,-h%3)
        found = set()
        for f in hx.reduced(D):
            for t in hx.encode(r,f):
                H = hx.hexagon(h,t)
                assert H['n']==n and sum(H['sides'])==h-3
                if H['feasible']:
                    found.add(tuple(H['cuts']))
        assert cuts==found
        count+=len(cuts)
    return dict(half_perimeter_limit=limit,parameter_pairs=len(tab),quadruples=count)


def lifting():
    tests = 0
    for p in range(2,300):
        if p==3 or any(p%i==0 for i in range(2,isqrt(p)+1)):
            continue
        x,y = next((x,y) for x in range(p) for y in range(p)
                   if (1+x*x+x*y+y*y)%p==0)
        for r in [(0,1,0),(1,0,0),(-1,2,5),(3,2,1),(2,-1,2)]:
            for a,b in [(x,y),(-x-y,x),(y,-x-y)]:
                z = (1,0,a,b)
                v = hx.mul(hx.mul(z,(0,*r)),hx.bar(z))[1:]
                if gcd(p,*v)==1:
                    break
            else:
                raise AssertionError("all three trials failed")
            q = hx.rgcd((p,0,0,0),z)
            assert hx.norm(q)==p
            s = hx.mul(hx.mul(q,(0,*r)),hx.bar(q))[1:]
            assert hx.size(s)==p*p*hx.size(r) and gcd(*s)==1
            tests+=1
    return tests


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("enable assertions")
    print(json.dumps(dict(census=census(4096),seeds=seed_tests(120),hexagons=cuts_test(32),
                          prime_lifts=lifting()),indent=2))

