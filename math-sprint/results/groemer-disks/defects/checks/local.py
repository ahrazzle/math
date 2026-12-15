"""Local inequalities for the defect argument. Reuse certified dyadic operations from Supplement II."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "outer" / "checks"))
from bounds import D, S, up, angle, term, funcs, plo, phi, rhi, qhi, verify_constants
import json


def p0(l):
    return min(2815 * S, 2900 * (l - 2 * S), 1050 * (l - 3 * S) + 2760 * S)


def p1(l):
    return min(4800 * S, 3000 * (l - 2 * S) + 25 * max(0, 100 * l - 285 * S))


def p2(l):
    return min(6950 * S, 6000 * (l - 2 * S))


def V(l):
    return min(5500 * (l - 2 * S), 6200 * S)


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
    diff = [
        10000 * (term(*s, f[2], 11 * S // 10, up(11 * S, 10)) - term(*s, f[2]))
        for s, f in zip(sides, fs)
    ]
    if sides[2][0] ** 2 < 4 * S * qhi and M < sum(p0(u) for l, u in sides):
        return False
    for i, (l, u) in enumerate(sides):
        ll, hh = t[i]
        if M + p0(l) < 9560 * angle(hh - plo // 3):
            return False
        if M < p1(u):
            return False
        if M - p1(u) < 9560 * angle(up(phi, 3) - ll):
            return False
        if M + p2(l) < 9560 * angle(hh - min(v[0] for j, v in enumerate(t) if j != i)):
            return False
        for j, v in enumerate(t):
            if i == j:
                continue
            k = 3 - i - j
            if M - p2(u) + p1(sides[j][0]) < 9560 * angle(v[1] - plo // 3):
                return False
            if M + p2(l) - p0(sides[k][1]) < 9560 * angle(hh - v[0]):
                return False
            if j < k and M - p0(u) + p0(sides[j][0]) + p0(sides[k][0]) < 19120 * angle(
                up(phi, 3) - ll
            ):
                return False
    for i, (l, u) in enumerate(sides):
        ll, hh = t[i]
        # gap .8 or gap .956 ordinary payment
        if M + p0(l) < 8000 * angle(hh - plo // 3) or M - p0(u) < 8000 * angle(
            up(phi, 3) - ll
        ):
            return False
        for j, v in enumerate(t):
            if i == j:
                continue
            k = 3 - i - j
            # A=H, B=L, C=M. A opposite i.  U from mixed, P to LH.
            if M + V(l) - p0(sides[k][1]) < 9560 * angle(hh - plo // 3) + 8000 * angle(
                up(phi, 3) - v[0]
            ):
                return False
            # A=M in M,L,L. i base, j=designated ML, k other ML.
            if M + p0(l) - V(sides[j][1]) < 8000 * angle(hh - plo // 3):
                return False
            # A=L in L,H,H. side j is central, k is outer.
            if M + diff[j] + p0(sides[k][0]) - p0(u) + 2040 * S < 17560 * angle(
                up(phi, 3) - ll
            ):
                return False
            if j < k:
                if M + p0(sides[j][0]) + p0(sides[k][0]) - p0(u) < 17560 * angle(
                    up(phi, 3) - ll
                ):
                    return False
                if M + diff[j] + diff[k] - p0(u) + 4080 * S < 17560 * angle(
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
