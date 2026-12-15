"""Second enumeration, working from the full base outwards.

Remove extreme points to list the convex layer sets. Use a mixed area
bound on a run of identical layers, then signed pyramid volumes.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
import json
from table import combine
from volume import area, hull, measure, mix


def layers(a,b):
    grid = frozenset(product(range(a),range(b)))
    todo = [frozenset()]
    seen = {frozenset()}
    retained = {}
    while todo:
        missing = todo.pop()
        # Vertical lines through the grid. Only their endpoints are needed.
        ends = []
        for x in range(a):
            for order in (range(b),range(b-1,-1,-1)):
                for y in order:
                    if (x,y) not in missing:
                        ends.append((x,y))
                        break
        poly = hull(ends)
        cells = len(grid)-len(missing)
        xs, ys = zip(*poly)
        d = area(poly)+2*(max(xs)-min(xs)+max(ys)-min(ys)+1-cells)
        assert d >= 0
        if len(missing)+d <= 9:
            solid = hull((x+i,y+j) for x,y in poly for i,j in product(range(2),repeat=2))
            assert area(solid)==2*cells+d
            retained[missing] = (poly,solid,d)
        # Do not prune on d here. It can decrease on removing a vertex.
        if len(missing)<9 and cells>1:
            for v in poly:
                larger = missing | {v}
                if larger not in seen:
                    todo.append(larger)
                    seen.add(larger)
    return retained,len(seen)


def one(a,b):
    profiles, visited = layers(a,b)
    stats = Counter(layer_sets=visited)
    possible = {(0,0)}

    @lru_cache(None)
    def changes(prev):
        H = profiles[prev][1]
        out = []
        for missing, (_,K,d) in profiles.items():
            if prev < missing:
                cost = 3*d + area(H)-area(K) + mix(K,H)
                assert cost >= 3
                if cost <= 19:
                    out.append((missing,cost))
        return out

    def representative(seq):
        key = [sorted(S) for S in seq]
        for i,j in ((1,0),(0,1),(1,1)):
            reflected = [sorted((a-1-x if i else x,b-1-y if j else y)
                                for x,y in S) for S in seq]
            if reflected < key:
                return False
        return True

    def visit(seq, cost):
        if len(seq)>1:
            if not representative(seq):
                return
            stats["runs_checked"] += 1
            # Lower corners at both ends of each run suffice.
            points = set()
            for z,S in enumerate(seq):
                if z and z+1<len(seq) and seq[z-1]==S==seq[z+1]:
                    continue
                points.update((x,y,z) for x,y in profiles[S][0])
            lost = sum(map(len,seq))
            m = measure(sorted(points))-6*(a*b*len(seq)-lost)
            assert m >= cost
            if m <= 19:
                possible.add((m,lost))
        for missing,charge in changes(seq[-1]):
            for q in range(1,(19-cost)//charge+1):
                visit(seq+[missing]*q,cost+q*charge)

    visit([frozenset()],0)
    changes.cache_clear()
    combine(a,b,possible)
    return stats


def main():
    total = Counter()
    for a in range(2,11):
        for b in range(a,11):
            total.update(one(a,b))
    return dict(bases=45, totals=total)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Python assertions required")
    print(json.dumps(main(),indent=2))
