"""Independently build both 120-site sets and recover primitive hull lengths."""

from itertools import combinations
from math import gcd
from collections import Counter
import json


def det(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def chain(points):
    h = []
    for p in points:
        while len(h) > 1 and det(h[-2], h[-1], p) <= 0:
            h.pop()
        h.append(p)
    return h[:-1]


def norm(a, b):
    x, y = a[0] - b[0], a[1] - b[1]
    return x * x + x * y + y * y


def hull(points):
    p = sorted(points)
    h = chain(p) + chain(p[::-1])
    counts = Counter()
    area = 0
    for a, b in zip(h, h[1:] + h[:1]):
        s = gcd(a[0] - b[0], a[1] - b[1])
        counts[norm(a, b) // (s * s)] += s
        area += det((0, 0), a, b)
    if len(p) != 120 or min(norm(a, b) for a, b in combinations(p, 2)) != 1:
        raise ValueError("size or distance")
    if area + sum(counts.values()) + 2 != 240:
        raise ValueError("missing sites")
    return dict(
        corners=h,
        area_sqrt3=area,
        steps_by_squared_half_length=dict(sorted(counts.items())),
    )


base = {(x, y) for x in range(-6, 7) for y in range(-6, 7) if abs(x + y) <= 6}
corners = [(6, 0), (0, 6), (-6, 6), (-6, 0), (0, -6), (6, -6)]
# Replace cuts of size 1,1 by cuts of size 2,0 at adjacent corners.
simple = hull(base - set(corners) - {(5, 1), (6, -1)} | {(0, 6)})
oblique = hull(base - set(corners) - {(5, 1)})
if simple["steps_by_squared_half_length"] != {1: 24, 3: 6} or oblique[
    "steps_by_squared_half_length"
] != {1: 23, 3: 5, 7: 1}:
    raise ArithmeticError("unexpected edge spectrum")
print(json.dumps(dict(basic=simple, oblique=oblique), indent=2))
