"""Reproduce the rounding identities, threshold example and distortion tests."""
from fractions import Fraction
from itertools import combinations, product
from math import atan2, cos, dist, floor, pi, sin, sqrt
from pathlib import Path
from random import Random
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from minimum import bound, centers, witness

vectors = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
s3 = sqrt(3)
alpha = 2 - s3
cutoff = 2 * sqrt(2)
kappa = (cutoff - 2) / alpha


def trace(steps):
    x = y = t = 0
    for i in steps:
        a, b = vectors[i % 6]
        t += x*b - y*a
        x += a
        y += b
    return x, y, t


def exact_runs():
    count = 0
    for a, b, c, d in product(range(15), repeat=4):
        q = a - d
        e, f = b + q, c - q
        if min(e, f) < 0:
            continue
        word = (a, b, c, d, e, f)
        x, y, t = trace(i for i, r in enumerate(word) for _ in range(r))
        assert (x, y) == (0, 0)
        assert t == 2*(a*b + a*c + b*c) - 2*b*q - q*q
        z = sum(word)**2 - 6*t
        assert z == (a+c-2*e)**2 + 3*(a-c)**2 + 3*q*q
        while z and z % 9 == 0:
            z //= 9
        assert z % 3 != 2
        count += 1
    return count


def square():
    # Two right triangles with common diagonal. Include shifts at both jumps.
    hits = [0]*3
    for i in range(96):
        t = Fraction(i, 96)
        a, b = Fraction(3, 4), Fraction(15, 4)
        k = sum(floor(t+h+Fraction(1, 4))-floor(t+h-Fraction(1, 4))
                for h in [a, b])
        assert k in (0, 2)
        hits[k] += 1
        for h in (a, b):
            tri = trace(floor(t+h+u) for u in (0, Fraction(9, 4), Fraction(15, 4)))
            assert (tri == (0, 0, 1)) == (k == 0)
        if k == 0:
            assert trace(floor(t+Fraction(3*j, 2)) for j in range(4)) == (0, 0, 2)
    assert hits == [48, 0, 48]
    return hits


def norm2(a, b):
    x, y = a[0]-b[0], a[1]-b[1]
    return x*x+x*y+y*y


def hull(points):
    def half(ps):
        out = []
        for c in ps:
            while len(out) > 1:
                a, b = out[-2:]
                if (b[0]-a[0])*(c[1]-a[1]) > (b[1]-a[1])*(c[0]-a[0]):
                    break
                out.pop()
            out.append(c)
        return out[:-1]
    pts = sorted(points)
    return half(pts) + half(reversed(pts))


def edges(ps):
    return zip(ps, ps[1:]+ps[:1])


def twice_area(poly):
    return sum(a*d-b*c for (a, b), (c, d) in edges(poly))


def sharpness():
    opt = vectors + [(0, 0)]
    strip = [(i, 0) for i in range(4)] + [(j, 1) for j in range(3)]
    ans = []
    for ps in (opt, strip):
        # Distance squared is four times norm2, hence <8 iff norm2 <2.
        count = sum(norm2(a, b) < 2 for a, b in combinations(ps, 2))
        poly = hull(ps)
        lengths = [max(abs(x-u), abs(y-v), abs(x+y-u-v))
                   for (x, y), (u, v) in edges(poly)]
        assert all(norm2(a, b) == k*k for (a, b), k in zip(edges(poly), lengths))
        ans.append([sum(lengths), twice_area(poly), count])
    assert ans == [[6, 6, 12], [7, 5, 11]]
    return ans


def perturbations():
    rng = Random(510825)
    trials = pairs = marked = 0
    for n in (3, 4, 5, 7, 8, 9, 10, 17, 19, 37, 61, 121, 163):
        p = bound(n)["steps"]
        lattice = list(centers(witness(n, p)))
        assert len(lattice) == n
        ref = [(2*i+j, s3*j) for i, j in lattice]
        pair_list = [(i, j, norm2(lattice[i], lattice[j]))
                     for i, j in combinations(range(n), 2)]
        adjacent = [(i, j) for i, j, k in pair_list if k == 1]
        assert len(adjacent) == 3*n-3-p
        for _ in range(15):
            a = rng.uniform(0.00002, 0.024)/n
            ps = [(x+rng.uniform(-a, a), y+rng.uniform(-a, a)) for x, y in ref]
            scale = (2+1e-10)/min(dist(ps[i], ps[j]) for i, j in adjacent)
            ps = [(x*scale, y*scale) for x, y in ps]
            poly = hull(ps)
            delta = (twice_area(poly)/2 + sum(dist(x, y) for x, y in edges(poly))
                     - (2*s3*(n-1) + alpha*p))
            assert 0 < delta < alpha
            trials += 1
            marked += int(bound(n)["exceptional"])
            for i, j, k in pair_list:
                d = dist(ps[i], ps[j])
                assert d >= 2 and -10*delta/7 <= d-2*sqrt(k) <= kappa*delta
                assert (d < cutoff) == (k == 1)
                pairs += 1
                if k == 1:
                    x, y = ps[i]
                    u, v = ps[j]
                    h = floor(3*atan2(v-y, u-x)/pi + 0.5)
                    assert vectors[h % 6] == tuple(b-a for a, b in zip(lattice[i], lattice[j]))
    return dict(packings=trials, exceptional_packings=marked, pairs=pairs)


def chords():
    # Sample barycentric chords, including endpoints at equality of each estimate.
    rng = Random(5447)
    count = 0
    for i, j, k in product(range(61), range(9), range(9)):
        x, b, c = pi/3+i*pi/360, 2+j/8, 2+k/8
        area = b*c*sin(x)/2
        samples = [(0, 0), (0, 1), (1, 0)]
        for _ in range(3):
            u = rng.random()
            samples.append((u, (1-u)*rng.random()))
        for (w, z), (r, s) in combinations(samples, 2):
            u, v = w-r, z-s
            model = dist((0, 0), (s3*(u+v), u-v))
            real = dist((0, 0), (cos(x/2)*(u*b+v*c), sin(x/2)*(u*b-v*c)))
            assert -10*(area-s3)/7-1e-12 <= real-model <= kappa*(area-s3)+1e-12
            count += 1
    return count


def polygon_gap():
    # Compute support over all cell vertices directly. These samples are
    # ordered chains, so different traversals of the same animal may repeat.
    total = best = at_gap = 0
    for k in (12, 18, 24, 30, 36, 42, 48, 54, 60, 72):
        R = 1/cos(pi/k)
        weight = R if k % 12 else 1
        steps = [(2*cos(2*pi*i/k), 2*sin(2*pi*i/k)) for i in range(k)]
        vertices = [(R*cos((2*i+1)*pi/k), R*sin((2*i+1)*pi/k)) for i in range(k)]
        gap = 12*alpha/k

        def check(ps):
            nonlocal total, best, at_gap
            poly = hull(ps)
            mixed = sum(max((b[0]-a[0])*v-(b[1]-a[1])*u for u, v in vertices)
                        for a, b in edges(poly))
            p = bound(len(ps))["steps"]
            delta = twice_area(poly)/2 + mixed - 2*s3*(len(ps)-1) - (2*weight-s3)*p
            total += 1
            if abs(delta) < 1e-9:
                best += 1
            elif abs(delta-gap) < 1e-9:
                assert k == 12
                assert sum(abs(dist(x, y)-2) < 1e-9 for x, y in combinations(ps, 2)) == 3*len(ps)-4-p
                at_gap += 1
            else:
                assert delta > gap

        def extend(ps):
            if len(ps) > 2:
                check(ps)
            if len(ps) == 4:
                return
            for dx, dy in steps:
                q = ps[-1][0]+dx, ps[-1][1]+dy
                if all(max((q[0]-x)*u+(q[1]-y)*v for u, v in steps) >= 4-1e-9
                       for x, y in ps[:-1]):
                    extend(ps+[q])

        extend([(0., 0.), (2., 0.)])
        check([(2*i, 0.) for i in range(4)] + [(2*i+1, s3) for i in range(3)])
    assert at_gap == 2
    return dict(inputs=total, optimal=best, at_gap=at_gap)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run with assertions enabled")
    print(json.dumps(dict(six_runs=exact_runs(), square_hits=square(),
                          seven_b_faces_contacts=sharpness(), near=perturbations(),
                          affine_chords=chords(), polygon_gap=polygon_gap()), indent=2))
