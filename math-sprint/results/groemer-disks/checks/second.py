"""Independent finite base of the second-window proof and analytic regressions."""
from itertools import combinations_with_replacement
from math import acos, asin, cos, pi, sin, sqrt
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from minimum import bound
from second import second, forbidden

alpha = 2-sqrt(3)
beta = 6*alpha/pi


def small():
    # No appeal to Dickson is needed in this range. Enumerate all rectangle
    # widths p <= q and opposite corner cuts l <= h, using b >= 2q.
    targets = {n: bound(n)["steps"] for n in range(14, 162)}
    limit = max(targets.values())+2
    available = set()
    for q in range(limit//2+1):
        for p in range(q+1):
            for l in range(p+1):
                for h in range(l, p+1):
                    n = (p+1)*(q+1)-l*(l+1)//2-h*(h+1)//2
                    b = 2*(p+q)-l-h
                    available.add((n, b))
                    d = (b+3)**2+3-12*n
                    assert d == (p+q-2*(l+h))**2 + 3*(p-q)**2 + 3*(l-h)**2
                    assert not forbidden(d)
    missing = []
    for n, p in targets.items():
        assert (n, p) in available
        fail = (n, p+1) not in available
        assert fail == forbidden((p+4)**2+3-12*n)
        if fail:
            assert not bound(n)["exceptional"]
            assert (n, p+2) in available
            missing.append(n)
    return dict(begin=14, end=161, max_q=limit//2, doubled=missing)


def sample_frames():
    count = 0
    for n in range(14, 10001):
        info = second(n)
        p = info["best_steps"]
        b = info["second_steps"]
        if n >= 162:
            assert b*b >= 7*((b+3)**2+3-12*n)
        if info["skips_one"]:
            assert not bound(n)["exceptional"]
            count += 1
        for B, tag in [(p, "minimum"), (b, "second")]:
            P, Q, L, H = info[tag]["rectangle"]
            poly = info[tag]["vertices"]
            area = length = 0
            for (x, y), (u, v) in zip(poly, poly[1:]+poly[:1]):
                area += x*v-y*u
                i, j = x-u, y-v
                assert i*j*(i+j) == 0
                length += max(abs(i), abs(j), abs(i+j))
            assert length == B and area == 2*P*Q-L**2-H**2 == 2*n-2-B
    return count


def triangles():
    # All triples in the short box form nonobtuse triangles.
    sides = [2+(2*sqrt(2)-2)*i/60 for i in range(61)]
    checks = 0
    psi = lambda a: 2*asin(a/4)-pi/3
    phi = lambda a: a*sqrt(16-a*a)/4-sqrt(3)
    for a, b, c in combinations_with_replacement(sides, 3):
        t = (a+b+c)/2
        area = sqrt(t*(t-a)*(t-b)*(t-c))
        assert area-sqrt(3)+1e-11 >= phi(a)+phi(b)+phi(c)
        for x, y, z in [(a, b, c), (b, c, a), (c, a, b)]:
            dev = acos((y*y+z*z-x*x)/(2*y*z))-pi/3
            assert -(psi(y)+psi(z))/2-1e-11 <= dev <= psi(x)+1e-11
            assert phi(x)+1e-11 >= beta*psi(x)
            checks += 1
    return checks


def long_test():
    count = 0
    for a, b, c in combinations_with_replacement([2+i/12 for i in range(60)], 3):
        if a+b <= c+1e-8:
            continue
        t = (a+b+c)/2
        area = sqrt(t*(t-a)*(t-b)*(t-c))
        raw = 0
        for x, y, z in [(a, b, c), (b, c, a), (c, a, b)]:
            raw += min(2, x*x/4)*(y*y+z*z-x*x)/(4*area)
        assert raw+1e-10 >= sqrt(3) + alpha*sum(x*x >= 8 for x in [a, b, c])
        count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run with assertions enabled")
    print(json.dumps(dict(base=small(), doubled_to_10000=sample_frames(),
                          short_angles=triangles(), capped_triangles=long_test()), indent=2))
