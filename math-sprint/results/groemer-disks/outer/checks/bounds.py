"""Dyadic interval certificate. All arithmetic in the proof uses integers."""

from functools import lru_cache
from math import factorial
from fractions import Fraction as F
import json

# D is one radian, S is one real unit in function values.
D = 1 << 23
S = 1 << 32
L = 314159265358979323846


def up(x, y):
    return -(-x // y)


plo = L * D // 10**20
phi = up((L + 1) * D, 10**20)
rlo = 17320508 * S // 10000000
rhi = up(17320509 * S, 10000000)
qlo = 1488254 * S // 10**6
qhi = up(1488255 * S, 10**6)


def mul(x, y):
    return (x * y) // S


def quo(x, y):
    return (x * S) // y


def verify_constants():
    # Machin's identity and successive alternating partial sums
    def atan_bounds(r):
        terms = [F((-1) ** k, (2 * k + 1) * r ** (2 * k + 1)) for k in range(20)]
        return sum(terms), sum(terms[:-1])

    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    pi0, pi1 = F(L, 10**20), F(L + 1, 10**20)
    r0, r1 = F(173205080756, 10**11), F(173205080757, 10**11)
    checks = (
        pi0 < 16 * a - 4 * d < 16 * b - 4 * c < pi1,
        F(rlo, S) < r0,
        r0**2 < 3 < r1**2,
        r1 < F(rhi, S),
        F(qlo, S) < 2 - 6 * (2 - r0) / pi0,
        2 - 6 * (2 - r1) / pi1 < F(qhi, S),
        S * 4**27 < factorial(27),
        D <= S,
    )
    if not all(checks):
        raise ValueError("rational enclosures failed")


def angle(x):
    return x * S // D


@lru_cache(None)
def trig(x):
    # At x/D, evaluate the Taylor polynomials of degrees 27,26
    # for sine and cosine. The common remainder is at most 4^27/27!.
    u = 0
    v = 0
    for k in range(27, -1, -1):
        if k % 2:
            u += (-1) ** (k // 2) * S
        else:
            v += (-1) ** (k // 2) * S
        if k:
            u = (u * x) // (k * D)
            v = (v * x) // (k * D)
    # Horner roundoff < exp(4), Taylor error < 1 fixed-point unit.
    return u - 60, u + 60, v - 60, v + 60


def funcs(x):
    a, b = x
    f = trig(a)
    g = trig(b)
    sl = min(f[0], g[0])
    if sl <= 0:
        raise ValueError("positive sine required")
    sh = S if 2 * a <= phi and 2 * b >= plo else max(f[1], g[1])
    cot = g[2] * S // (g[1] if g[2] >= 0 else g[0])
    return sl, sh, cot


def term(lo, hi, cot, caplo=qlo, caphi=qhi):
    return mul(
        cot,
        min(caplo, mul(lo, lo) // 4) if cot >= 0 else min(caphi, up(hi * hi, 4 * S)),
    )


def side(s, lo, hi):
    return max(2 * S, quo(2 * s[0], hi)), up(2 * s[1] * S, lo)


def signed(k, t):
    return k * t // 100


def Jcost(a, b, c, modes):
    # a=J, b=V, c=X, side of X is the selected radial side x
    fs = [funcs(i) for i in (a, b, c)]
    lo = min(i[0] for i in fs)
    hi = min(i[1] for i in fs)
    sides = [side(i, lo, hi) for i in fs]
    if all(i[1] * 10 <= 21 * S for i in sides):
        return True
    Q = sum(term(*i, j[2]) for i, j in zip(sides, fs)) - rhi
    A, Y, X = sides
    base = Q + mul((S + rlo) // 2, A[0] - 2 * S)
    # pay=2 means p(y)+B(x).
    for cj, tv, tx, pay in modes:
        res = (
            base
            + signed(cj, angle(plo // 3 - a[1]))
            + signed(tv, angle(b[0] - up(phi, 3)))
            + signed(tx, angle(c[0] - up(phi, 3)))
        )
        if pay:
            res -= up(57 * min(Y[1] - 2 * S, up(63 * S, 100)), 100)
        if pay == 2:
            res -= min(S // 2, up(36 * (X[1] - 2 * S), 100))
        if res < 0:
            return False
    return True


def Icost(a, b, c, modes):
    # a=I, b=X opposite the outer radial side, c=Y
    i, x, y = [funcs(z) for z in (a, b, c)]
    xl = max(2 * S, quo(2 * x[0], i[1]))
    # Negative cotangent gets the full q, positive cotangent only needs a lower bound.
    xx = mul(x[2], qhi if x[2] < 0 else min(qlo, mul(xl, xl) // 4))
    B = min(S // 2, signed(36, xl - 2 * S))
    yl = max(2 * S, quo(2 * y[0], i[1]))
    for H, penalty in modes:
        yy = (
            mul(y[2], qhi if y[2] < 0 else min(qlo, mul(yl, yl) // 4))
            if H != 331
            else y[2]
        )
        val = i[2] + xx + yy - rhi + signed(H, angle(a[0] - up(phi, 3))) + penalty
        if H == 331:
            val += B
        if val < 0:
            return False
    return True


def cover(kind, modes):
    small = 3 * D // 20 if kind == "J" else D // 10
    high = up(phi, 2) if kind == "J" else up(phi, 3)
    begin = small if kind == "J" else D // 5
    test = Jcost if kind == "J" else Icost
    stack = [(begin, high, small, phi - 2 * small, small, phi - 2 * small)]
    count = 0
    while stack:
        cell = stack.pop()
        low = sum(cell[0::2])
        hi = sum(cell[1::2])
        if low > phi or hi < plo:
            continue
        arr = [
            (max(x, plo - hi + y), min(y, phi - low + x))
            for x, y in zip(cell[0::2], cell[1::2])
        ]
        if any(x > y for x, y in arr):
            continue
        count += 1
        if test(*arr, modes):
            continue
        w, i = max((y - x, i) for i, (x, y) in enumerate(arr))
        if w <= 2:
            raise AssertionError((kind, [(x / D, y / D) for x, y in arr], modes))
        a, b = arr[i]
        m = (a + b) // 2
        for new in ((a, m), (m, b)):
            arr[i] = new
            stack.append(tuple(z for p in arr for z in p))
    return count


if __name__ == "__main__":
    verify_constants()
    J = [(191, 140, 0, 2), (102, 0, 0, 0), (103, 0, 0, 0)]
    J.extend((c, 140, t, 0) for c in (102, 103) for t in (0, 140))
    I = [
        (331, 70 * angle(plo // 3) // 100),
        (243, 494 * S // 1000),
        (153, 156 * S // 1000),
    ]
    print(
        json.dumps(
            dict(
                J_boxes=cover("J", J),
                I_boxes=cover("I", I),
                J_cases=len(J),
                I_cases=len(I),
                angle_unit=D,
                value_unit=S,
            ),
            indent=2,
        )
    )
