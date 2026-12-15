"""Exhaust the possible end profiles from the outermost layer inward."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
import json
from table import combine


def lower(points):
    result = []
    for x, y in points:
        while len(result) >= 2:
            a, b = result[-2]
            c, d = result[-1]
            if (c-a)*(y-b) > (d-b)*(x-a):
                break
            result.pop()
        result.append((x, y))
    return result


def hull(points):
    pts = sorted(set(points))
    if len(pts) <= 1:
        return pts
    return lower(pts)[:-1] + lower(reversed(pts))[:-1]


def area2(poly):
    return sum(a*d-b*c for (a,b), (c,d) in zip(poly, poly[1:]+poly[:1]))


def integral2(length, grid, depth, axis):
    """Twice the integral of the lower convex envelope of projected depths."""
    vals = [min(depth[p] for p in grid if p[axis] == i) for i in range(length)]
    graph = lower(enumerate(vals))
    return sum((j-i)*(x+y) for (i,x), (j,y) in zip(graph, graph[1:]))


def integral6(pts, depth):
    """Six times the integral of the lower roof. Planes have integer data."""
    result = 0
    seen = set()
    for (x,y,u), (r,s,v), (g,h,w) in combinations(pts, 3):
        if u+v+w == 0:
            continue
        det = (r-x)*(h-y) - (s-y)*(g-x)
        if not det:
            continue
        A = (v-u)*(h-y) - (w-u)*(s-y)
        B = (r-x)*(w-u) - (g-x)*(v-u)
        C = det*u - A*x - B*y
        if det < 0:
            A,B,C,det = -A,-B,-C,-det
        face = []
        for i,j,z in pts:
            d = det*z - A*i - B*j - C
            if d < 0:
                break
            if d == 0:
                face.append((i,j))
        else:
            key = tuple(face)
            if key in seen:
                continue
            seen.add(key)
            polygon = hull(face)
            a = polygon[0]
            for b,c in zip(polygon[1:], polygon[2:]):
                result += area2([a,b,c])*(depth[a]+depth[b]+depth[c])
    return result


def outer_sets(a, b):
    """All unions of corner rectangles of total covered cardinality at most 9."""
    rectangles = set()
    for i,j in product(range(1,a+1), range(1,b+1)):
        if i*j <= 9:
            for r,s in product((0,a-i), (0,b-j)):
                rectangles.add(frozenset(product(range(r,r+i),range(s,s+j))))
    bins = [set() for _ in range(10)]
    bins[0].add(frozenset())
    for rect in sorted(rectangles, key=len, reverse=True):
        for size in range(8,-1,-1):
            for old in bins[size]:
                new = rect | old
                if size < len(new) <= 9:
                    bins[len(new)].add(new)
    for bucket in bins[1:]:
        yield from bucket


def canonical(a, b, tip):
    start = sorted(tip)
    return all(start <= sorted((a-1-x if i else x,b-1-y if j else y) for x,y in tip)
               for i,j in ((1,0),(0,1),(1,1)))


def caps(a, b):
    grid = frozenset(product(range(a), range(b)))
    U = 2*(a-1)*(b-1)
    possible = {(0,0)}
    counts = Counter()

    @lru_cache(None)
    def layer(missing):
        poly = hull(grid-missing)
        xs, ys = zip(*poly)
        w = max(xs)-min(xs) + max(ys)-min(ys)
        sides = (min(xs)>0) + (min(ys)>0) + (max(xs)<a-1) + (max(ys)<b-1)
        u = area2(poly)
        d = u + 2*(w+1-len(grid)+len(missing))
        assert d >= 0 and d+sides >= 1
        return d, sides, u, poly

    def extend(seq, budget, options):
        counts["caps"] += 1
        depth = Counter(p for S in seq for p in S)
        depth.update({p:0 for p in grid-seq[0]})
        loss = integral6([(x,y,depth[x,y]) for x,y in sorted(seq[0])] +
                         [(x,y,0) for x,y in layer(seq[0])[3]], depth)
        loss += 3*(integral2(a,grid,depth,0)+integral2(b,grid,depth,1))
        omitted = sum(depth.values())
        excess = 6*omitted-loss
        assert excess >= 0
        if excess <= 19:
            possible.add((excess, omitted))
        for S, charge in options:
            if charge <= budget and S <= seq[-1]:
                extend(seq+[S], budget-charge, options)

    for tip in outer_sets(a,b):
        if tip == grid or not canonical(a,b,tip):
            continue
        counts["unions"] += 1
        d, sides, u, _ = layer(tip)
        if len(tip)+d > 9:
            continue
        remaining = (19-U+u)//3 - d - sides
        if remaining < 0:
            continue
        counts["tips"] += 1
        options = []
        if remaining:
            for size in range(1,len(tip)+1):
                for sub in combinations(tip,size):
                    S = frozenset(sub)
                    d1,s1,_,_ = layer(S)
                    if d1+s1 <= remaining:
                        options.append((S,d1+s1))
        extend([tip],remaining,options)
    layer.cache_clear()
    return possible, counts


def main():
    total = Counter()
    rows = {}
    for a in range(2,11):
        for b in range(a,11):
            possible, counts = caps(a,b)
            total.update(counts)
            row = combine(a,b,possible)
            # The small table depends only on the dimensions truncated at six.
            key = str(min(a,6))+"x"+str(min(b,6))
            assert rows.setdefault(key,row) == row
    return dict(bases=45, totals=total, table=rows)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Python assertions required")
    print(json.dumps(main(),indent=2))
