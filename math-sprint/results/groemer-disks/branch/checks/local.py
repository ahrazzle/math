"""Uniform 1.52 cap. Reuse certified dyadic operations from Supplement II."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "outer" / "checks"))
from bounds import D, S, up, angle, term, funcs, plo, phi, rhi, verify_constants
import json

qhi = up(S * 152, 100)
term0 = term


def term(x, y, k):
    return term0(x, y, k, S * 152 // 100, qhi)


def p0(l):
    return min(2940 * S, 2900 * (l - 2 * S), 1350 * (l - 3 * S) + 2820 * S)


def p1(l):
    return min(4800 * S, 3000 * (l - 2 * S) + 25 * max(0, 100 * l - 285 * S))


def p2(l):
    return min(6950 * S, 6000 * (l - 2 * S))


def box(t, scale):
    fs = [funcs(a) for a in t]
    r0, r1 = scale
    # C is the smallest angle. Its side c=2/r, with 0<r<=1.
    sides = [
        (
            max(2 * S, 2 * f[0] * S * D // (r1 * fs[2][1])),
            up(2 * f[1] * S * D, r0 * fs[2][0]) if r0 else 8 * S,
        )
        for f in fs[:2]
    ]
    sides.append((2 * S * D // r1, up(2 * S * D, r0) if r0 else 8 * S))
    if sides[0][1] * 100 <= 208 * S:
        return True
    M = (sum(term(*s, f[2]) for s, f in zip(sides, fs)) - rhi) * 10000
    # Fully saturated triples follow from the equilateral lower bound.
    if sides[2][0] ** 2 < 4 * S * qhi and M < sum(p0(u) for l, u in sides):
        return False
    for i, (l, u) in enumerate(sides):
        ll, hh = t[i]
        if M + p0(l) < 9630 * angle(hh - plo // 3):
            return False
        if M < p1(u):
            return False
        if M - p1(u) < 9630 * angle(up(phi, 3) - ll):
            return False
        if M + p2(l) < 9630 * angle(hh - min(v[0] for j, v in enumerate(t) if j != i)):
            return False
        for j, v in enumerate(t):
            if i == j:
                continue
            k = 3 - i - j
            if M - p2(u) + p1(sides[j][0]) < 9630 * angle(v[1] - plo // 3):
                return False
            if M + p2(l) - p0(sides[k][1]) < 9630 * angle(hh - v[0]):
                return False
            if j < k and M - p0(u) + p0(sides[j][0]) + p0(sides[k][0]) < 19260 * angle(
                up(phi, 3) - ll
            ):
                return False
    return True


def cover():
    e = D // 6
    stack = [((plo // 3, phi - 2 * e), (e, up(phi, 2)), (e, up(phi, 3)), (0, D))]
    count = 0
    while stack:
        cur = stack.pop()
        t = cur[:3]
        l = sum(x for x, y in t)
        h = sum(y for x, y in t)
        if l > phi or h < plo:
            continue
        arr = [(max(x, plo - h + y), min(y, phi - l + x)) for x, y in t]
        if any(x > y for x, y in arr) or any(
            arr[i][1] < arr[j][0] for i, j in ((0, 1), (1, 2), (0, 2))
        ):
            continue
        count += 1
        if box(arr, cur[3]):
            continue
        arr.append(cur[3])
        w, i = max(((y - x) * (2 if i == 3 else 1), i) for i, (x, y) in enumerate(arr))
        a, b = arr[i]
        if b - a <= 2:
            raise ArithmeticError([(x / D, y / D) for x, y in arr])
        m = (a + b) // 2
        for z in ((a, m), (m, b)):
            arr[i] = z
            stack.append(tuple(arr))
    return count


if __name__ == "__main__":
    verify_constants()
    print(json.dumps({"boxes": cover()}, indent=2))
