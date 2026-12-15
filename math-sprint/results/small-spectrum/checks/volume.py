"""Exact signed pyramid volume of the convex hull of translated unit cubes."""
from math import gcd
from itertools import combinations

def hull(p):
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
    p = sorted(set(p))
    return tuple(chain(p)+chain(reversed(p))) if len(p)>1 else tuple(p)
def area(h):
    return sum(a*d-b*c for (a,b),(c,d) in zip(h,h[1:]+h[:1]))
def mix(K,H):
    return sum(max((u-a)*(y-b)-(v-b)*(x-a) for u,v in H) for (a,b),(x,y) in zip(K,K[1:]+K[:1]))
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
    for j in range(3):
        total += 3*area2(p[:j]+p[j+1:] for p in pts)
    return total + 6*(1+sum(max(col)-min(col) for col in zip(*pts)))


def area2(p):return area(hull(p))
