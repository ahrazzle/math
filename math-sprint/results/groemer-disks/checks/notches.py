"""Sections 16 to 19. Exact lattice examples and rational margins, with
floating-point stress tests of the local estimates. Python standard library.
"""
from bisect import bisect_right
from fractions import Fraction as F
from itertools import combinations_with_replacement, accumulate
import json
from math import acos, asin, cos, pi, sin, sqrt
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from prices import values, q, beta
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from minimum import bound, witness, centers

rt = sqrt(3)
tau = pi/3
lam = 2*beta/3
R = (1+rt)/2


def exact():
    # Only the elementary 3.14 < pi < 22/7 is external.
    p = F(22, 7)
    a = F("1.73205")
    b = F("1.73206")
    t = F("1.4142")
    assert a*a < 3 < b*b and t*t < 2
    alpha = 2-b
    u = F(".342")
    assert 4*(2-a)/F('3.14') < u
    assert u*p/6+u*u/4 < alpha
    assert (2+u*p/4+(7*u/4)**2)**2 < 7
    assert 2+(7*u/4)**2+u*p/4+u*u/4 < 2*t
    assert (F(".64")-u/2)*12/p > 7*u/2
    assert 2*alpha*2 > 1 and 4*alpha*14 > 15
    assert (F("2.7")**2*(16-F("2.7")**2)/16) > F("1.992")**2
    assert F("1.992")-b > F(".259") > F(".58")*25*p/180
    for k in (F("1.8225"), 2):
        assert 4*k-(k+1-F("1.48"))**2 > F("2.30")**2
    assert 2*b+F(".601")-2*F("1.992") < F(".084") < (2-b)/3
    assert 2-2*(1+b)*(1-t/2) > F(".399")
    # Taylor upper bound on sin(42.5 degrees) would be the wrong direction.
    # We need 2 asin(2.7/4) < 85 degrees. Use a Taylor lower bound.
    for deg, y in ((F("42.5"), F("2.7")/4), (51, F("2.075")/F("2.7"))):
        x = deg*F("3.14")/180
        assert x-x**3/6+x**5/120-x**7/5040 > y


def data(a,b,c):
    j = acos((b*b+c*c-a*a)/(2*b*c))
    v = acos((a*a+b*b-c*c)/(2*a*b))
    w = pi-j-v
    return j,v,w,values(a,b,c,(2,2,2))-rt


def prices():
    sides = sorted(set([2+i/12 for i in range(61)] +
                       [2.0001,2*sqrt(q),2.7,2*sqrt(2),2*rt,3.26]))
    count = pairs = obtuse = ties = long = 0
    tol = 1e-9
    for a in sides:
        rows = []
        H = 2*asin(min(a,2*sqrt(2))/4)
        for b,c in combinations_with_replacement(sides,2):
            if not c-b+1e-9 < a < b+c-1e-9:
                continue
            j,v,w,m = data(a,b,c)
            assert v+tol >= w
            assert m+tol >= lam*max(abs(x-tau) for x in (j,v,w))
            assert m+tol >= beta*(H-tau)+lam*(v-(pi-H)/2)
            if a >= 2.7:
                h = values(a,b,c,(2,q,q))
                assert h+tol >= 1.991
                if c >= 2*sqrt(q):
                    assert h > 2.30
                if h <= 2*rt+.601-1.991:
                    assert v < 51*pi/180 and j > 78*pi/180
                long += 1
            count += 1
            rows.append((j,v,w,m))
        rows.sort()
        angles = [x[0] for x in rows]
        # Maximise the signed one-end request by aligning the two larger
        # end angles. For both ends the orientation cancels. Prefix minima
        # check all compatible pairs without taking their Cartesian product.
        one = list(accumulate((m-lam*(v-tau) for _,v,_,m in rows), min))
        both = list(accumulate((m-lam*(v+w-2*tau) for _,v,w,m in rows), min))
        for j,v,w,m in rows:
            if j <= tau+1e-10:
                continue
            k = bisect_right(angles,pi-j+1e-12)
            if k == 0:
                continue
            left = m-4*lam*(j-tau)
            gap1 = left-lam*(v-tau)+one[k-1]
            gap2 = left-lam*(v+w-2*tau)+both[k-1]
            assert min(gap1,gap2) >= -tol
            pairs += k
            if j > pi/2+1e-10:
                obtuse += k
            if abs(min(gap1,gap2)) < 1e-11:
                assert abs(j-pi/2) < 1e-9 and abs(v-pi/4) < 1e-9
                ties += 1
    assert obtuse and ties
    return dict(face_tests=count, long_edge_tests=long, compatible_pairs=pairs,
                obtuse_first=obtuse, sharp_rows=ties)


def rejected():
    # A stronger request with beta instead of lambda at a marked end.
    for a,c,cap in [(3.26,10/3,q),(2.02,19/6,2)]:
        j,v,_,_ = data(a,2,2)
        i,u,_,_ = data(a,2,c)
        assert j>tau and i+j<pi
        total = values(a,2,2,(2,cap,cap))+values(a,2,c,(2,cap,cap))-2*rt
        assert total < 3*beta*(j-tau)+beta*(v+u-2*tau)-.02


def cut_tests():
    tests = 0
    for j in range(1,1801):
        v = j*pi/3600
        profile = 2*sin(v)-4*R*(1-cos(v/2))
        u = v/tau
        assert profile+1e-11 >= min(u,1-1.202*(u-1))
        for b,c in ((2,2),(2,2.01),(2,2.2),(2.4,3),(2,13),(4,4)):
            l = sqrt(b*b+c*c+2*b*c*cos(v))
            cost = b*c/2*sin(v)-R*(b+c-l)
            assert cost+1e-11 >= b*c/4*profile
            if u>1 and cost<.436:
                assert asin(min(b,c)*sin(v)/l) >= .56*tau
            tests += 1
    return tests


def hull(points):
    def half(seq):
        a = []
        for x,y in seq:
            while len(a)>1:
                i,j = a[-2]
                k,l = a[-1]
                if (k-i)*(y-j)-(l-j)*(x-i) > 0:
                    break
                a.pop()
            a.append((x,y))
        return a[:-1]
    p = sorted(points)
    return half(p)+half(reversed(p))


def norm2(p,t):
    x,y = p[0]-t[0],p[1]-t[1]
    return x*x+y*y+x*y


def example():
    # In these lattice coordinates a determinant unit is sqrt(3) in area.
    assert bound(121)["steps"]==37 and bound(122)["steps"]==36
    cuts = witness(122,36)
    points = set(centers(cuts))
    assert len(points)==122
    def facts(ps):
        poly = hull(ps)
        edges = list(zip(poly,poly[1:]+poly[:1]))
        lengths = sorted(norm2(a,b) for a,b in edges)
        return sum(i*l-j*k for (i,j),(k,l) in edges), lengths
    area,lengths = facts(points)
    assert area==206 and sum(round(sqrt(d)) for d in lengths)==36
    assert all(round(sqrt(d))**2==d for d in lengths)
    for p in hull(points):
        rest = points-{p}
        area,lengths = facts(rest)
        lengths.remove(3)
        assert area==205 and all(round(sqrt(d))**2==d for d in lengths)
        assert sum(round(sqrt(d)) for d in lengths)==34
        near = sorted(t for t in rest if norm2(p,t)==1)
        assert len(near)==3
        assert sorted(norm2(a,b) for a,b in combinations_with_replacement(near,2)
                      if a!=b)==[1,1,3]
    # Gap = 2 sqrt(3) + rho*(2 sqrt(3) - 6).
    # At 2 rho = 1 + sqrt(3), twice this gap has both coefficients zero.
    assert (2*3-6, 4+2-6)==(0,0)
    return dict(frame122=cuts, removed=hull(points)[0], area_sqrt3=205,
                perimeter=[68,2], reference_area_sqrt3=203, reference_perimeter=74)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("run with assertions enabled")
    exact()
    rejected()
    print(json.dumps(dict(**prices(), cuts=cut_tests(), corner121=example()),indent=2))
