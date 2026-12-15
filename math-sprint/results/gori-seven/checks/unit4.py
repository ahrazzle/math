"""Numerical cross-check of the explicit four-dimensional unit path."""
from itertools import combinations, permutations
from math import pi, sqrt, cos, sin, tan, fsum
import json


def det(rows):
    terms = []
    for p in permutations(range(4)):
        s = (-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:])
        for i,x in enumerate(p):
            s *= rows[i][x]
        terms.append(s)
    return fsum(terms)


def check():
    vertices = [(0.,)*4]
    steps = []
    for j in range(7):
        d = tuple((-1)**j*f(2*k*pi*j/7)/sqrt(2) for k in (2,3) for f in (cos,sin))
        assert abs(sum(x*x for x in d)-1)<1e-12
        steps.append(d)
        vertices.append(tuple(x+y for x,y in zip(vertices[-1],d)))
    minors = [det(q) for q in combinations(steps,4)]
    assert min(minors)>0 or max(minors)<0
    # Exhaust the supporting hyperplanes, cone their facets to vertex 0.
    faces = []
    for q in combinations(range(8),4):
        p = vertices[q[0]]
        def diff(i):
            return tuple(x-y for x,y in zip(vertices[i],p))
        sides = [det([diff(i) for i in q[1:]]+[diff(j)]) for j in range(8) if j not in q]
        assert min(map(abs,sides))>1e-8
        if min(sides)>0 or max(sides)<0:
            faces.append(q)
    vol = fsum(abs(det([vertices[i] for i in q])) for q in faces)/24
    assert len(faces)==20
    assert abs(vol-abs(fsum(minors))/24)<1e-11
    assert abs(vol-49*sqrt(7)/(384*tan(pi/7)))<1e-11
    return dict(vertices=len(vertices),facets=len(faces),minors=len(minors),volume=round(vol,10))


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    print(json.dumps(check(),indent=2))
