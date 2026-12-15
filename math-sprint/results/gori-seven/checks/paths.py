"""Numerical illustrations of the optimal path, independent of the proof checker.

Run with seven positive lengths for an example. The dual bound uses the computed
weights after rescaling. The output coordinates are approximations.
"""
from itertools import combinations
from math import atan, cos, fsum, isfinite, pi, sin, sqrt, tan
from random import Random
import json
import sys


def frequency(t):
    lo,hi = 0.0,sum(t)
    for _ in range(100):
        s = (lo+hi)/2
        if fsum(atan(v/s) for v in t)>pi:
            lo = s
        else:
            hi = s
    return (lo+hi)/2


def diagonal(t,s):
    T = sum(t)
    q = [v/(s*s+v*v) for v in t]
    return [v/T+2*a/sum(q) for v,a in zip(t,q)]


def weights(L):
    t = list(L)
    for j in range(800):
        s = frequency(t)
        p = diagonal(t,s)
        ratios = [l/sqrt(v*d) for l,v,d in zip(L,t,p)]
        if max(abs(z-1) for z in ratios)<2e-13:
            break
        t = [v*z for v,z in zip(t,ratios)]
    else:
        raise ArithmeticError("Fixed-point iteration failed to converge")
    scale = sum(l*l/v for l,v in zip(L,t))/3
    return [v*scale for v in t]


def det(u,v,w):
    a,b,c = u
    x,y,z = v
    r,s,t = w
    return a*(y*t-z*s)+b*(z*r-x*t)+c*(x*s-y*r)


def sub(u,v):
    return tuple(x-y for x,y in zip(u,v))


def volume(points):
    # Independent triangulation of the convex hull. Strict convexity makes
    # every supporting face triangular. Use the origin as cone vertex.
    total = []
    count = 0
    for i,j,k in combinations(range(len(points)),3):
        a,b,c = points[i],points[j],points[k]
        signs = [det(sub(b,a),sub(c,a),sub(p,a)) for l,p in enumerate(points)
                 if l not in (i,j,k)]
        if min(signs)>0 or max(signs)<0:
            count += 1
            total.append(abs(det(a,b,c)))
    assert count==2*len(points)-4
    return fsum(total)/6


def make(L):
    if len(L)<3 or not all(isfinite(l) and l>0 for l in L):
        raise ValueError("At least three finite positive lengths required")
    t = weights(L)
    s = frequency(t)
    total = sum(t)
    den = sqrt(sum(v/(s*s+v*v) for v in t))
    phase = 0.
    edges = []
    points = [(0.,0.,0.)]
    for l,v in zip(L,t):
        x = complex(cos(phase),sin(phase))/(v+1j*s)
        phase += 2*atan(v/s)
        e = (v/sqrt(total),sqrt(2)*v*x.real/den,sqrt(2)*v*x.imag/den)
        assert abs(sqrt(sum(z*z for z in e))/l-1)<1e-10
        edges.append(e)
        points.append(tuple(a+b for a,b in zip(points[-1],e)))
    minors = [det(*tri) for tri in combinations(edges,3)]
    assert min(minors)>0
    bound = sqrt(total)*s/6
    actual = volume(points)
    assert abs(actual/bound-1)<1e-9
    assert abs(fsum(minors)/(6*bound)-1)<1e-10
    return dict(lengths=L,weights=t,vertices=points,hull_volume=actual,
                path_bound=bound,scope="numerical approximation")


def run():
    rng = Random(612)
    for n in range(3,13):
        v = make([1.]*n)
        assert abs(v["path_bound"]-n*n/(18*sqrt(3)*tan(pi/n)))<1e-10
        for _ in range(12):
            make([10**rng.uniform(-0.7,0.7) for j in range(n)])
    for L in [[1,2,3,4,5,6,7],[1,1,1,9,9,9,9],[1,2,7,11,3,1,2],[8,2,1,3,6,5,9]]:
        v = make(L)
        assert abs(v["path_bound"]-make(sorted(L))["path_bound"])<1e-10
    assert abs(make([1.]*7)["path_bound"]-3.263618287620209)<1e-11
    return dict(counts=[3,12],unit=10,unequal=120,permutation_checks=4,
                seven_unit_volume_rounded=round(make([1.]*7)['path_bound'],10))


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    print(json.dumps(make(list(map(float,sys.argv[1:]))) if len(sys.argv)>1 else run(),indent=2))
