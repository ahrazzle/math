"""
Optional discovery experiment for the marked transfer table. The LP maximizes a
common residual on sampled triangles. It uses SciPy HiGHS. The proof instead uses
the integer table and an exhaustive interval cover. Multiple LP optima are possible.

The initial variables distinguish parent and child prices and rates. Immediately
before solving we identify P with p, B with T and the auxiliary rate U with C.
Unused columns are left in the original order to preserve solver tie breaking.
"""

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack
from math import pi, sqrt

rt = sqrt(3)
tau = pi / 3
q = 2 - 2 * (2 - rt) / tau
knots = np.array(
    [
        2,
        2.1,
        2.25,
        2.4,
        2.5,
        2.52,
        2.55,
        2.6,
        2.625,
        2.65,
        2.7,
        2.75,
        2.8,
        2.85,
        2.9,
        3,
        3.1,
        3.2,
        3.3,
        3.4,
        3.5,
        3.6,
        3.7,
        3.8,
        3.9,
        4,
        4.25,
        4.5,
    ]
)


def solve(u=1.72, z=1.58, spec=2.7, grid=None, show=True):
    n = len(knots)
    if grid is None:
        grid = np.unique(
            np.r_[
                knots,
                np.arange(2, 3.8, 0.04),
                2**1.5,
                2 * sqrt(u),
                2 * sqrt(z),
                np.arange(3.8, 6, 0.15),
                7,
                8,
                9,
                10,
                12,
                15,
                20,
                25,
                32,
                42,
            ]
        )
    i, j, k = np.indices((len(grid),) * 3, dtype=np.int32).reshape(3, -1)
    f = (
        (grid[i] + grid[j] > grid[k] + 0.002)
        & (grid[i] + grid[k] > grid[j] + 0.002)
        & (grid[k] + grid[j] > grid[i] + 0.002)
    )
    i, j, k = i[f], j[f], k[f]
    a, x, y = grid[i], grid[j], grid[k]
    A = np.arccos((x * x + y * y - a * a) / (2 * x * y))
    X = np.arccos((a * a + y * y - x * x) / (2 * a * y))
    Y = pi - X - A
    w, d, e = A - tau, X - tau, Y - tau
    cot = np.stack([1 / np.tan(t) for t in (A, X, Y)])
    fac = np.minimum(1, (a + x + y - 6) * 3)
    fac = np.maximum(fac, 0)
    caps = [np.minimum(l * l / 4, u) for l in (a, x, y)]
    S1 = np.minimum(a * a / 4, z) * cot[0] + caps[1] * cot[1] + caps[2] * cot[2] - rt
    S2 = np.minimum(a * a / 4, q) * cot[0] + caps[1] * cot[1] + caps[2] * cot[2] - rt
    S3 = S2 - caps[1] * cot[1]
    base = np.minimum(0.34, 0.34 * (a - 2))
    names = "pZPBTWsb"
    # W=price through marked base, B=marked active radial, T=marked parent radial
    size = 3 + len(names) * n
    bounds = [(2.2, 2.68), (-0.5, 0.2), (0.01, 2.68)]
    target = np.zeros(size)
    target[1] = -1
    for nm in names:
        if nm == "s":
            bounds.extend([(0.66, 0.99)] * n)
        elif nm == "b":
            bounds.extend([(min(1.58, t * t / 4), min(1.58, t * t / 4)) for t in knots])
        elif nm == "Z":
            bounds.extend([(0, min(2.8, 1.365 * (t - 2))) for t in knots])
        else:
            bounds.extend(
                [(0, 0) if i == 0 else (0, 2.6 if nm == "W" else 1.4) for i in range(n)]
            )
    # variables C, slack, U parent, t=spec-C
    # both transitions on the shared edge adjusted by t, it faces angle A
    rowspec = [
        (S1, [(2, w), ("p", j, 1), ("p", k, 1), ("Z", i, -1)]),
        (S1, [(2, -w), ("p", j, -1), ("p", k, -1), ("Z", i, 1)]),
        (S1 + spec * w, [(2, w), (0, w), ("T", j, 1), ("T", k, 1), ("Z", i, -1)]),
        (S1 + spec * e, [(2, -w), (0, e), ("T", j, -1), ("p", k, -1), ("W", i, 1)]),
        (S1, [(0, w), ("P", j, 1), ("P", k, 1), ("Z", i, -1)]),
        (S1 + spec * e, [(0, w + e), ("B", j, 1), ("P", k, 1), ("W", i, -1)]),
        (S2 - base, [(0, -w), ("P", j, -1), ("P", k, -1)]),
        (S2 - base + spec * w, [("B", j, -1), ("B", k, -1)]),
        (
            S3 - base + spec * w + (spec * tau + 1.022 * tau - 3) / 2,
            [("s", j, -cot[1]), ("B", k, -1)],
        ),
    ]
    rowspec = [(b, [(1, fac)] + L) for b, L in rowspec]
    idx = np.minimum(n - 2, np.searchsorted(knots, grid, "right") - 1)
    rel = np.minimum(1, (grid - knots[idx]) / (knots[idx + 1] - knots[idx]))

    def select(r, which):
        b, L = rowspec[r]
        N = len(which)
        ii = np.arange(N)
        cols = []
        vals = []
        for term in L:
            if len(term) == 2:
                v, t = term
                cols.append(0 * ii + v)
                vals.append(t[which])
            else:
                nm, v, t = term
                ids = v[which]
                p0 = idx[ids] + 3 + n * names.index(nm)
                h = rel[ids]
                if np.ndim(t):
                    t = t[which]
                cols.extend((p0, p0 + 1))
                vals.extend(((1 - h) * t, h * t))
        return (
            coo_matrix(
                (np.hstack(vals), (np.tile(ii, len(vals)), np.hstack(cols))),
                shape=(N, size),
            ),
            b[which],
        )

    rowspec = [
        (
            b,
            [
                (
                    ({"P": "p", "B": "T"}.get(g[0], g[0]), *g[1:])
                    if len(g) == 3
                    else (0 if g[0] == 2 else g[0], g[1])
                )
                for g in L
            ],
        )
        for b, L in rowspec
    ]
    V = 0
    sol = np.zeros(size)
    sol[0] = sol[2] = 2.6
    rhs = []
    M = []
    for nm in "pZPBTW":
        mat = np.zeros((n - 1, size))
        l = 3 + n * names.index(nm)
        for r in range(n - 1):
            mat[r, l + r : l + r + 2] = [1, -1]
        M.append(coo_matrix(mat))
        rhs.extend([0] * (n - 1))
    for it in range(130):
        T = np.vstack([np.interp(grid, knots, l) for l in sol[3:].reshape(-1, n)])
        worst = []
        for r, (b, L) in enumerate(rowspec):
            val = -b
            for term in L:
                if len(term) == 2:
                    v, t = term
                    val = val + t * sol[v]
                else:
                    nm, v, t = term
                    val = val + t * T[names.index(nm), v]
            top = np.argmax(val)
            worst.append([val[top], r, a[top], x[top], y[top]])
            if val[top] < 1e-7:
                continue
            ids = np.flatnonzero(val > 1e-7)
            # one per base length, plus top of each radial size
            where = []
            for col in (i, j, k):
                best = np.zeros(len(grid))
                np.maximum.at(best, col[ids], val[ids])
                where.append(ids[best[col[ids]] == val[ids]])
            wids = np.unique(np.hstack(where))
            mat, b0 = select(r, wids)
            M.append(mat)
            rhs.extend(b0)
        if max(worst)[0] < 1e-7:
            break
        res = linprog(target, A_ub=vstack(M).tocsr(), b_ub=rhs, bounds=bounds)
        if not res.success:
            raise RuntimeError(res.message)
        sol = res.x
        if show and it % 5 == 0:
            print(
                "iteration", it, len(rhs), sol[:3], np.round(max(worst), 6), flush=True
            )
    if max(worst)[0] >= 1e-7:
        raise RuntimeError("unfinished")
    if show:
        print("finished", it, u, z, spec, sol[:3], np.round(max(worst), 6), flush=True)
    out = {nm: np.round(l, 6).tolist() for nm, l in zip(names, sol[3:].reshape(-1, n))}
    out.update(C=round(sol[0], 6), u=u, z=z, spec=spec, knots=knots.tolist())
    if show:
        np.set_printoptions(linewidth=160)
        print(" a", *names)
        print(np.round(np.vstack((knots, sol[3:].reshape(-1, n))).T, 4))
    return out


if __name__ == "__main__":
    import sys

    data = solve(show=False)
    print("rate", data["C"], file=sys.stderr)
    for i in range(len(data["knots"])):
        print(
            *(
                int(round(data[name][i] * 1000000))
                for name in ["knots", "p", "T", "Z", "W", "s"]
            )
        )
