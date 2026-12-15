"""No full layer, longest side three, excess at most fourteen."""
from collections import Counter
from itertools import combinations, product
import json

from volume import area, hull, measure, mix
from witnesses import criterion


def layers(a,b):
    grid = list(product(range(a),range(b)))
    for size in range(1,len(grid)):
        for points in combinations(grid,size):
            K = hull((x+i,y+j) for x,y in points for i,j in product(range(2),repeat=2))
            d = area(K)-2*size
            w = sum(all(p[j]!=v for p in points) for j in range(2)
                    for v in (0,(a,b)[j]-1))
            assert d+w>=1
            if d+w<=2:
                yield frozenset(points),K,d,w


def examine(a,b):
    cnt = Counter()
    for I,J,L in product(layers(a,b), repeat=3):
        trip = (I,J,L)
        n = sum(len(P[0]) for P in trip)
        if n<12 or sum(P[2]+P[3] for P in trip)>4:
            continue
        if not I[0]&J[0] or not J[0]&L[0]:
            continue
        full = I[0]|J[0]|L[0]
        if any(all(p[j]!=v for p in full) for j in range(2)
               for v in (0,(a,b)[j]-1)):
            continue
        cnt["profiles"] += 1
        U,V = hull(I[1]+J[1]),hull(J[1]+L[1])
        # A slab between joint polygons A and B contributes at least
        # 2|A| + 2|B| + 2V(A,B) to sixfold volume.
        bound = -6*n
        for A,B in ((I[1],U),(U,V),(V,L[1])):
            bound += area(A)+area(B)+(mix(A,B)+area(A))
        if bound>14:
            continue
        cnt["measured"] += 1
        pts = [(x,y,z) for z,P in enumerate(trip) for x,y in P[0]]
        m = measure(pts)-6*n
        assert m>=bound
        if m in (10,11,13,14):
            assert criterion(n,m), (n,m,pts)
            cnt["accepted_"+str(m)] += 1
    return cnt


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Python assertions required")
    print(json.dumps({str(a)+"x"+str(b):examine(a,b)
                      for a,b in ((2,2),(2,3),(3,3))},indent=2,sort_keys=True))
