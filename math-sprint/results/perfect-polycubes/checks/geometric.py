"""Cross-check classification on tight trees without using the core recursion."""
from functools import lru_cache
from itertools import combinations, permutations, product
from math import prod
import json
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from classify import classify


def sign(p):
    return (-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:])


def normalized_volume(points):
    """Exact factorial times volume by recursive coning to the first vertex.
    In each face, prefix extends its affine basis to one of the ambient space.
    """
    points = sorted(set(points))
    d = len(points[0])
    if d==1:
        return points[-1][0]-points[0][0]

    @lru_cache(None)
    def det(keys):
        a = points[keys[0]]
        M = [[x-y for x,y in zip(points[k],a)] for k in keys[1:]]
        den = 1
        eps = 1
        for j in range(d-1):
            if M[j][j]==0:
                k = next((l for l in range(j+1,d) if M[l][j]),None)
                if k is None:
                    return 0
                M[j],M[k] = M[k],M[j]
                eps *= -1
            pivot = M[j][j]
            for k in range(j+1,d):
                for l in range(j+1,d):
                    value = M[k][l]*pivot-M[k][j]*M[j][l]
                    assert value%den==0
                    M[k][l] = value//den
            den = pivot
        return eps*M[-1][-1]

    def cone(prefix,face):
        r = d-len(prefix)
        if len(face)==r+1:
            return abs(det(tuple(sorted(prefix+face))))
        v = face[0]
        facets = set()
        for b in combinations(face[1:],r):
            z = prefix+b
            h = sign(z+(v,))*det(tuple(sorted(z+(v,))))
            if h==0:
                continue
            support = set(b)
            for i in face[1:]:
                if i in support:
                    continue
                w = sign(z+(i,))*det(tuple(sorted(z+(i,))))
                if h*w<0:
                    break
                if w==0:
                    support.add(i)
            else:
                facets.add(tuple(sorted(support)))
        return sum(cone(prefix+(v,),f) for f in facets)
    return cone((),tuple(range(len(points))))


def shift(p,j,s):
    return p[:j]+(p[j]+s,)+p[j+1:]


def orbit(points):
    m = len(points[0])
    width = tuple(max(c) for c in zip(*points))
    target = tuple(sorted(width))
    for p in permutations(range(m)):
        if tuple(width[i] for i in p)!=target:
            continue
        for bits in product((0,1),repeat=m):
            y = tuple(sorted(tuple(width[j]-a[j] if b else a[j]
                                   for b,j in zip(bits,p)) for a in points))
            yield y,sign(p)*(-1)**sum(bits)


def rotation_count(points):
    return 1 if any(a==points and s<0 for a,s in orbit(points)) else 2


def acyclic(points):
    """An i cut separates two j edges exactly when j depends on i."""
    n = len(points[0])
    edges = [(v,j) for v in points for j in range(n) if shift(v,j,1) in points]
    assert len(edges)==len(points)-1
    deps = [set() for i in range(n)]
    for v,i in edges:
        left = {j for w,j in edges if j!=i and w[i]<=v[i]}
        right = {j for w,j in edges if j!=i and w[i]>v[i]}
        for j in left & right:
            deps[j].add(i)
    for k in range(n):
        for i in range(n):
            if k in deps[i]:
                deps[i].update(deps[k])
    return all(i not in deps[i] for i in range(n))


def equal(points,width):
    d = len(width)
    axes = [i for i,t in enumerate(width) if t]
    for r in range(2,len(axes)+1):
        for a in combinations(axes,r):
            corners = tuple(tuple(v[i] for i in a) for v in points)
            if normalized_volume(corners)!=prod(width[i] for i in a):
                return False
    return True


def census(d,limit):
    current = {((0,)*d,)}
    report = []
    for n in range(1,limit+1):
        following = set()
        perfect = free = rotations = 0
        for points in sorted(current):
            widths = [max(c) for c in zip(*points)]
            ok = equal(points,widths)
            assert ok==acyclic(points),points
            check = classify(points)
            assert ok==check["perfect"] and check["maximum"]==(ok and max(widths)-min(widths)<=1)
            if ok:
                perfect += 1
                if max(widths)-min(widths)<=1:
                    free += 1
                    rotations += rotation_count(points)
            if n==limit:
                continue
            for j,w in enumerate(widths):
                for s in (-1,1):
                    for a in points:
                        if a[j]!=(w if s==1 else 0):
                            continue
                        new = points+(shift(a,j,s),)
                        if s<0:
                            new = tuple(shift(v,j,1) for v in new)
                        following.add(min(k for k,_ in orbit(new)))
        report.append([n,len(current),perfect,free,rotations])
        current = following
    return report


def stars():
    results = {}
    for k in range(2,7):
        zero = (0,)*k
        a = [shift(zero,j,1) for j in range(k)]
        b = [shift(v,(j-1)%k,-1) for j,v in enumerate(a)]
        val = normalized_volume([zero]+a+b)
        assert val==2**k-1
        results[k] = val
    return results


def main():
    return dict(stars=stars(),legend=["size","tight","perfect","free","rotations"],
                census={d:census(d,n) for d,n in [(2,9),(3,9),(4,7)]})


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    print(json.dumps(main(),indent=2))

