"""Interval check for propagation across a shared base. Run from checks/."""

from bounds import (
    D,
    S,
    up,
    angle,
    mul,
    term,
    funcs,
    plo,
    phi,
    rhi,
    signed,
    verify_constants,
)
import json


def downshift(x):
    return 57 * min(x - 2 * S, 63 * S // 100) // 100


def upshift(x):
    return up(57 * min(x - 2 * S, up(63 * S, 100)), 100)


def bridge(A, X, Y, r, parts):
    # r = 2 / a. The two radial lengths use the sine law.
    f, g, h = map(funcs, (A, X, Y))
    r0, r1 = r
    r1 = min(r1, up(g[1] * D, f[0]), up(h[1] * D, f[0]))
    if r1 < r0:
        return True

    def lens(v):
        l = max(2 * S, 2 * v[0] * S * D // (r1 * f[1]))
        h = up(2 * v[1] * S * D, r0 * f[0]) if r0 else 8 * S
        return l, h

    a, b = 2 * S * D // r1, up(2 * S * D, r0) if r0 else 8 * S
    x, u = lens(g)
    y, v = lens(h)
    if max(b, u, v) * 10 <= 21 * S:
        return True
    M = term(a, b, f[2], 2 * S, 2 * S) + term(x, u, g[2]) + term(y, v, h[2]) - rhi
    if parts & 1:
        J = (
            M
            + signed(196, angle(plo // 3 - A[1]))
            - upshift(u)
            - upshift(v)
            + min((40 * a + 10 * S) // 100, 154 * S // 100, signed(108, a - 2 * S))
        )
        if J < 0:
            return False
    if parts & 2:
        I = (
            M
            + signed(196, angle(A[0] - up(phi, 3)))
            + downshift(x)
            + downshift(y)
            - min(
                up(40 * b + 10 * S, 100), up(154 * S, 100), up(108 * (b - 2 * S), 100)
            )
        )
        if I < 0:
            return False
    if parts & 8:
        # The two signs for c=1.91, used at a single high fan
        if (
            M
            + signed(191, angle(plo // 3 - A[1]))
            - upshift(u)
            - upshift(v)
            + min(149 * S // 100, signed(104, a - 2 * S))
            < 0
        ):
            return False
        if (
            M
            + signed(191, angle(A[0] - up(phi, 3)))
            + downshift(x)
            + downshift(y)
            - min(up(149 * S, 100), up(104 * (b - 2 * S), 100))
            < 0
        ):
            return False
    if parts & 4:
        Q = M - term(a, b, f[2], 2 * S, 2 * S) + term(a, b, f[2])
        if (
            Q + signed(70, angle(plo // 2 - A[1])) - upshift(u) - upshift(v) - up(S, 5)
            < 0
        ):
            return False
    return True


def cover(parts=15):
    e = D // 10
    stack = [((e, phi - 2 * e), (e, phi - 2 * e), (e, up(phi, 2)), (0, D))]
    count = 0
    while stack:
        cur = stack.pop()
        t = cur[:3]
        l = sum(x for x, y in t)
        h = sum(y for x, y in t)
        if l > phi or h < plo:
            continue
        arr = [(max(x, plo - h + y), min(y, phi - l + x)) for x, y in t]
        if any(x > y for x, y in arr) or arr[1][1] < arr[2][0]:
            continue
        arr.append(cur[-1])
        count += 1
        if bridge(*arr, parts):
            continue
        w, i = max(((y - x) * (2 if i == 3 else 1), i) for i, (x, y) in enumerate(arr))
        a, b = arr[i]
        if b - a <= 2:
            raise ValueError((parts, [(x / D, y / D) for x, y in arr]))
        m = (a + b) // 2
        for z in ((a, m), (m, b)):
            arr[i] = z
            stack.append(tuple(arr))
    return count


if __name__ == "__main__":
    verify_constants()
    print(json.dumps({"bridge_boxes": cover()}, indent=2))
