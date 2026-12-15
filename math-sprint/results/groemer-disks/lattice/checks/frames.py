"""Exact finite certificate and constructive minimizer on a full packing lattice.
No arguments checks all required k < 480. Two arguments choose n and rational rho
in the closed interval [3/2 + sqrt(3), sqrt(3)/(2*(1 + sqrt(3) - sqrt(7)))].
"""

import json, sys
from fractions import Fraction as F
from math import gcd
from math import isqrt
from itertools import permutations
from functools import lru_cache


def cap(k):
    return (k + 3) ** 2 + 3


def steps(n):
    return isqrt(12 * n - 4) - 2


def cut(r):
    t, u = divmod(r, 6)
    return (t + 1) * (3 * t + u)


def maximum(s):
    t = (isqrt(9 + 12 * s) - 3) // 6
    r = 6 * t + (s - 3 * t * (t + 1)) // (t + 1)
    if not cut(r) <= s < cut(r + 1):
        raise ArithmeticError("inverse")
    return r


def frames(k, D):
    for z in range(isqrt(D // 3) + 1):
        for y in range(isqrt(D // 3 - z * z) + 1):
            v = D - 3 * (y * y + z * z)
            for x in [isqrt(v), -isqrt(v)]:
                if x * x != v:
                    continue
                S = [
                    k + 3 * z + x + 3 * y,
                    k - 3 * z - 2 * x,
                    k + 3 * z + x - 3 * y,
                    k - 3 * z + x + 3 * y,
                    k + 3 * z - 2 * x,
                    k - 3 * z + x - 3 * y,
                ]
                if all(q >= 0 and q % 6 == 0 for q in S):
                    yield tuple(q // 6 for q in S)


@lru_cache(None)
def cycles(r):
    t, u = divmod(r, 6)
    a = [t + 1] * u + [t] * (6 - u)
    options = [a]
    for i in [0, u]:
        if i + 1 < 6 and a[i] == a[i + 1] and a[i] > 0:
            b = a.copy()
            b[i] += 1
            b[i + 1] -= 1
            options.append(b)
    return [
        (b, sum(w * (w + 1) // 2 for w in b))
        for a in options
        for b in sorted(set(permutations(a)))
    ]


@lru_cache(None)
def get(k, D):
    return list(frames(k, D))


def find(k, D, r):
    for b, t in cycles(r):
        if 12 * t > D:
            continue
        for a in get(k, D - 12 * t):
            if all(a[i] >= b[i] + b[i - 1] for i in range(6)):
                return a, b


def check(t):
    if not t:
        raise ArithmeticError("certificate rejected")


dirs = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))


def witness(k, n, r):
    a, b = find(k, cap(k) - 12 * n, r)
    check(len(a) == len(b) == 6 and min(b) >= 0 and sum(b) == r and sum(a) == k)
    word = []
    for i, (x, y) in enumerate(dirs):
        u, v = dirs[(i + 1) % 6]
        j = a[i] - b[i - 1] - b[i]
        check(j >= 0)
        if j:
            word.append((j * x, j * y))
        if b[i]:
            word.append((b[i] * (x + u), b[i] * (y + v)))
    x = y = area = border = 0
    corners = []
    for u, v in word:
        corners.append((x, y))
        area += x * v - y * u
        border += gcd(u, v)
        x += u
        y += v
    check(x == y == 0 and area > 0 and area + border + 2 == 2 * n and border + r == k)
    return dict(
        k=k,
        r=r,
        frame=a,
        cuts=b,
        vertices=corners,
        area_sqrt3=area,
        perimeter=[2 * (k - 2 * r), 2 * r],
    )


def test():
    count = 0
    for k in range(3, 480):
        for n in range(3, cap(k) // 12 + 1):
            d = cap(k) - 12 * n
            L = steps(n)
            if 25 * (k - L) ** 2 > d:
                continue
            r = maximum(d // 12)
            if 5 * (k - L) > r - maximum((cap(L) - 12 * n) // 12):
                continue
            witness(k, n, r)
            count += 1
    check(count == 361965)
    check(
        steps(120) == 35
        and [maximum((cap(k) - 1440) // 12) for k in (35, 36, 37)] == [0, 6, 9]
    )
    print(json.dumps(dict(pairs=count, last_k=479, sharp_120=[0, 6, 9]), indent=2))


def sign(x, y):
    # Sign of x+y*sqrt(3), with rational inputs.
    if x < 0:
        return -sign(-x, -y)
    if y >= 0:
        return int(x + y > 0)
    return 1 if x * x > 3 * y * y else -1


def solve(n, p):
    x, y = 2 * p, 2 * p - 1
    if (
        n < 3
        or sign(p - F(3, 2), -1) < 0
        # 2p(1+sqrt3-sqrt7)<=sqrt3, square the positive sides.
        or sign(7 * x * x - x * x - 3 * y * y, -2 * x * y) < 0
    ):
        sys.exit(
            "input out of range: need n >= 3 and rho in "
            "[3/2 + sqrt(3), sqrt(3)/(2*(1 + sqrt(3) - sqrt(7)))]"
        )
    L = steps(n)
    best = []
    for k in range(L, 2 * L + 1):
        r = maximum((cap(k) - 12 * n) // 12)
        if k == L:
            r0 = r
        if 5 * (k - L) > r - r0:
            continue
        x, y = 2 * p * (k - 2 * r), 2 * n - 2 - k + r + 2 * p * r
        comp = sign(x - X, y - Y) if best else -1
        if comp < 0:
            best = []
            X = x
            Y = y
        if comp <= 0:
            best.append((k, r))
    print(
        json.dumps(
            dict(
                n=n, rho=str(p), minimizing_frames=[witness(k, n, r) for k, r in best]
            ),
            indent=2,
        )
    )


if __name__ == "__main__":
    if len(sys.argv) == 1:
        test()
    else:
        solve(int(sys.argv[1]), F(sys.argv[2]))
