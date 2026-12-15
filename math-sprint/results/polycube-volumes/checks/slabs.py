"""Exact exhaustive checks for thickness two. Standard library, Python 3.9+."""
from functools import lru_cache
from itertools import product
from math import isqrt
from collections import Counter
import json


def hull(points):
    pts = sorted(set(points))
    def chain(seq):
        out = []
        for x, y in seq:
            while len(out) >= 2:
                a, b = out[-2]
                c, d = out[-1]
                if (c-a)*(y-b) > (d-b)*(x-a):
                    break
                out.pop()
            out.append((x,y))
        return out[:-1]
    return tuple(chain(pts) + chain(reversed(pts)))


def area2(p):
    return sum(a*d-b*c for (a,b), (c,d) in zip(p,p[1:]+p[:1]))


@lru_cache(maxsize=100000)
def mixed4(a,b):
    return area2(hull((x+u,y+v) for x,y in a for u,v in b))-area2(a)-area2(b)


def volume6(a,b,u):
    # The three successive sections are a, u=conv(a union b), b.
    # Minkowski interpolation between them is exact on each unit slab.
    s = mixed4(a,u)+mixed4(b,u)
    assert s%2 == 0
    return area2(a)+area2(b)+2*area2(u)+s//2


def composite(n):
    return any(n%i==0 for i in range(2,isqrt(n)+1))


def three(n):
    return any(n%i==0 and composite(n//i) for i in range(2,isqrt(n)+1))


def check(a,b):
    cells = list(product(range(a),range(b)))
    t = len(cells)
    allmask = (1<<t)-1
    faces = [sum(1<<i for i,c in enumerate(cells) if c[axis]==edge)
             for axis,w in enumerate((a,b)) for edge in (0,w-1)]
    def spans(mask):
        return all(mask & face for face in faces)
    valid = [spans(i) for i in range(1<<t)]
    # Record planar components to test 3D connectivity by propagation.
    adj = [sum(1<<j for j,(u,v) in enumerate(cells) if abs(u-x)+abs(v-y)==1)
           for x,y in cells]
    def comps(mask):
        out = []
        while mask:
            s = mask & -mask
            front = s
            while front:
                i = (front & -front).bit_length()-1
                new = adj[i] & mask & ~s
                s |= new
                front = (front ^ (1<<i)) | new
            mask ^= s
            out.append(s)
        return out
    parts = [comps(i) for i in range(allmask+1)]
    def connected(i,j):
        groups = parts[i]+parts[j]
        seen = groups[0]
        while True:
            prev = seen
            for g in groups:
                if g & seen:
                    seen |= g
            if seen == (i|j):
                # Every component must meet the opposite side or there
                # might be isolated components wholly outside 'seen'.
                return all(g&j for g in parts[i]) and all(g&i for g in parts[j])
            if prev == seen:
                return False
    counts = [bin(i).count("1") for i in range(allmask+1)]
    polys = [hull((x+u,y+v) for k,(x,y) in enumerate(cells) if mask>>k&1
                  for u,v in product(range(2),repeat=2)) for mask in range(1<<t)]
    tally = Counter()
    found = {10:set(),11:set(),13:set()}
    for i in range(1,allmask+1):
        for j in range(1,i+1):
            n = counts[i]+counts[j]
            if n<5 or not i&j or not valid[i|j] or not connected(i,j):
                continue
            mult = 1 if i==j else 2
            tally["tested"] += mult
            m = volume6(polys[i],polys[j],polys[i|j])-6*n
            if m==10:
                assert n+2 == 2*a*b and three(n+2), (a,b,i,j,n,m)
            if m==11 and n>=7:
                assert three(n+2) or (n%2 and composite((n+3)//2)) or n%6==2, (a,b,i,j,n,m)
            if m==13 and n>=7:
                assert n%4==0 or n%6==1, (a,b,i,j,n,m)
            if m in found:
                tally["m="+str(m)] += mult
                found[m].add(n)
    return {"box":[2,a,b],**tally,"sizes":{k:sorted(v) for k,v in found.items()}}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    print(json.dumps([check(a,b) for a,b in [(2,2),(2,3),(2,4),(2,5),(3,3)]],indent=2))
