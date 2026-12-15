"""Second calculation using size masks and the hull of all cube vertices."""
from collections import defaultdict
from itertools import combinations, product
from math import gcd
from pathlib import Path
import json

# Adapted from checks/examples.py of the prime obstruction note.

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



def mark():
    # The first verifier packs sixfold volumes. Here each bit is a size n.
    masks = defaultdict(int)
    for a in range(2,72):
        for b in range(1,72-a+1):
            for c in range(2,74-a-b):
                size = a+b+c+1
                if size < 7:
                    continue
                v = a*b*c+3*(a*b+a*c+b*c)+6*size
                def span(limit):
                    return (2**(max(size,limit)+1)-2**size)
                if b>1 and c>2 and (a-1)*(b-1)*(c-2)>=2:
                    l = min(a-3,b-2,c-3)
                    bit = span(sum((j+1)*(j+2)//2 for j in range(l+1)))
                    for loss in [0,1,2]:
                        masks[v-loss] |= bit
                else:
                    masks[v] |= 2**size
                # Count the points of OIG one column at a time.
                triangle = 1+sum(1+(c-1)*x//a for x in range(a))
                rect = sum((1+(c-1)*x//a)*max(1,b-b*x//(a-1)
                               -int((b*x)%(a-1)!=0)) for x in range(a))
                bit = span(max(triangle+b+1,rect))
                k = 0
                while k*a <= (a-1)*(c-1):
                    for t in range(b+1):
                        masks[v-3-k*(b+3)-t] |= bit
                    k += 1
    return masks


def main():
    masks = mark()
    needed = set()
    minimum = 12
    for T in range(92,20173):
        def peak(n):
            x,y,z = (n-1)//3,n//3,(n+1)//3
            return x*y*z+3*(x*y+x*z+y*z)+6*n
        while peak(minimum)<T:
            minimum += 1
        last = min((T-20)//6,(T+281)//24)
        if last<minimum:
            continue
        remaining = (2**(last+1)-2**minimum) & ~masks[T]
        while remaining:
            n = remaining.bit_length()-1
            needed.add((n,T-6*n))
            remaining -= 2**n
    count = len(needed)
    for n,m,points in json.loads(Path(__file__).with_name("witnesses.json").read_text()):
        cells = [tuple(p) for p in points]
        assert measure(corners(cells))==6*n+m
        needed.remove((n,m))
    assert not needed
    return dict(size_mask_exceptions=count,full_corner_hulls=count)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Python assertions required")
    print(json.dumps(main(),indent=2))
