"""Second implementation of the cover, using shortest length rather than its reciprocal.

Run from any directory with Python 3. Pass 0, 1 or 2 to check only that shortest side.
"""

import sys
from pathlib import Path
from bisect import bisect_right
from functools import lru_cache

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[1] / "outer" / "checks"))
from bounds import D, S, up, angle, term, funcs, plo, phi, rhi, verify_constants

M = 10**6
C = 2605085
t = 2700000 - C
table = [
    list(map(int, row.split()))
    for row in (here / "prices.txt").read_text().splitlines()
]
knots = [row[0] * S for row in table]


@lru_cache(200000)
def point(length):
    value = min(length * M, knots[-1])
    i = min(len(knots) - 2, bisect_right(knots, value) - 1)
    if i < 0:
        raise ArithmeticError("short side")
    low, high = table[i], table[i + 1]
    d = high[0] - low[0]
    return tuple(
        ((knots[i + 1] - value) * x + (value - knots[i]) * y) // d
        for x, y in zip(low[1:], high[1:])
    ) + (i,)


def terms(bounds, m):
    A, X, Y, R = bounds
    g = [funcs(B) for B in (A, X, Y)]
    lengths = [
        (max(2 * S, R[0] * S * h[0] // (D * g[m][1])), up(R[1] * S * h[1], D * g[m][0]))
        for h in g
    ]
    lengths[m] = (angle(R[0]), angle(R[1]))
    if all(u * 1000 <= 2005 * S for l, u in lengths):
        return True
    a, x, y = lengths
    fs = [v[2] for v in g]
    lo, hi = angle(A[0] - up(phi, 3)), angle(A[1] - plo // 3)
    ca = term(*a, fs[0])
    sq = [term(*s, f) for s, f in zip(lengths, fs)]
    Q = (sum(sq) - rhi) * M
    get = 340000 * min(S, a[0] - 2 * S)
    give = 340000 * min(S, a[1] - 2 * S)
    if Q + get < 1022000 * hi or Q - give < -1022000 * lo:
        return False

    def side(v):
        p = min(359100 * S, 570000 * (lengths[v][0] - 2 * S))
        reduced = term(*lengths[v], fs[v], 11 * S // 10, up(11 * S, 10))
        return min(sq[v] * M + p, reduced * M + 258000 * S)

    if (ca - rhi) * M + side(1) + side(2) - give < -1960000 * lo:
        return False

    def fixed(v, k):
        return term(*lengths[v], fs[v], k * S // 100, up(k * S, 100))

    Xc, Yc = fixed(1, 172), fixed(2, 172)
    U = (fixed(0, 158) + Xc + Yc - rhi) * M
    I = (ca + Xc + Yc - rhi) * M - give
    px, tx, _, _, sx, i = point(x[0])
    qx, ux, _, _, hx, j = point(x[1])
    py, ty = point(y[0])[:2]
    qy, uy = point(y[1])[:2]
    Z, W = point(a[0])[2:4]
    z, w = point(a[1])[2:4]
    # A tabulated floor in units S*M needs at most one more unit for an upper bound.
    if U < max(
        C * hi + qx + qy - Z + 2,
        -C * lo - px - py + z + 1,
        (C - t) * hi + ux + uy - Z + 2,
    ):
        return False
    if U + t * angle(Y[0] - up(phi, 3)) < max(
        C * hi + ux + qy - W + 2, -C * lo - tx - py + w + 1
    ):
        return False
    if I < max(-C * lo - px - py, -2700000 * lo - tx - ty):
        return False
    vals = [sx, hx] + [row[5] * S for row in table[i + 1 : j + 1]]
    kc = min(vals) if fs[1] >= 0 else max(vals) + 1
    return (ca + Yc - rhi) * M + kc * fs[
        1
    ] // S + ty + 448000 * S - give >= -2700000 * lo


def cover(m):
    eps = D // 25
    stack = [[(eps, phi - 2 * eps)] * 3 + [(2 * D, 9 * D // 2)]]
    count = 0
    while stack:
        box = stack.pop()
        l = sum(x for x, y in box[:3])
        h = sum(y for x, y in box[:3])
        if l > phi or h < plo:
            continue
        cur = [(max(x, plo - h + y), min(y, phi - l + x)) for x, y in box[:3]]
        if any(y < max(x, cur[m][0]) for x, y in cur):
            continue
        cur.append(box[3])
        count += 1
        if terms(cur, m):
            continue
        _, i = max(((y - x) * (1 if i == 3 else 2), i) for i, (x, y) in enumerate(cur))
        x, y = cur[i]
        if y - x <= 2:
            raise ValueError(cur)
        mid = (x + y) // 2
        for part in ((x, mid), (mid, y)):
            cur[i] = part
            stack.append(cur.copy())
    return count


if __name__ == "__main__":
    verify_constants()
    for m in ([int(sys.argv[1])] if len(sys.argv) > 1 else range(3)):
        print(m, cover(m), flush=True)
