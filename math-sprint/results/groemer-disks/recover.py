"""Decode a proposed optimal disk contact graph from rational centers."""
import argparse
from collections import defaultdict, deque
from fractions import Fraction as Q
from itertools import product
import json
from math import isqrt
import sys

from minimum import bound

DIR = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))


def sub(p, q):
    return p[0]-q[0], p[1]-q[1]


def add(p, q):
    return p[0]+q[0], p[1]+q[1]


def det(p, q):
    return p[0]*q[1] - p[1]*q[0]


def norm(v):
    return v[0]**2 + v[1]**2


def hull(points):
    def part(ps):
        stack = []
        for x in ps:
            while len(stack) >= 2 and det(sub(stack[-1], stack[-2]), sub(x, stack[-1])) <= 0:
                stack.pop()
            stack.append(x)
        return stack[:-1]
    p = sorted(points)
    return part(p) + part(reversed(p))


def sides(poly):
    return zip(poly, poly[1:]+poly[:1])


def graph(points):
    """Return all pairs at distance < 2 sqrt(2). Reject any overlaps."""
    bins = defaultdict(list)
    adj = [set() for _ in points]
    for i, p in enumerate(points):
        a, b = p[0]//2, p[1]//2
        for u, v in product(range(a-2, a+3), range(b-2, b+3)):
            for j in bins.get((u, v), ()):
                z = norm(sub(p, points[j]))
                if z < 4:
                    raise ValueError(f"Disks {j} and {i} overlap")
                if z < 8:
                    adj[i].add(j)
                    adj[j].add(i)
        bins[a, b].append(i)
    return adj


def develop(adj, steps):
    """Recognize a complete triangular lattice polygon with this labeled graph."""
    n = len(adj)
    if sum(map(len, adj)) != 2*(3*n - 3 - steps) or not adj[0]:
        return None
    j = min(adj[0])
    sites = {0: (0, 0), j: (1, 0)}
    todo = deque([(0, j)])
    done = set()
    while todo:
        i, j = todo.popleft()
        key = min(i, j), max(i, j)
        if key in done:
            continue
        done.add(key)
        d = sub(sites[j], sites[i])
        if d not in DIR:
            return None
        t = DIR.index(d)
        free = [add(sites[i], DIR[(t+s) % 6]) for s in (1, -1)]
        common = sorted(adj[i] & adj[j])
        if len(common) > 2 or (not common and n > 2):
            return None
        for k in common:
            if k in sites:
                if sites[k] not in free:
                    return None
                free.remove(sites[k])
        for k in common:
            if k not in sites:
                # Reflection is arbitrary for the first face. All later faces
                # have an already embedded triangle on one side of their edge.
                sites[k] = free.pop(0)
            todo.extend(((i, k), (j, k)))
    if len(sites) != n:
        return None
    reverse = {pt: i for i, pt in sites.items()}
    if len(reverse) != n:
        return None
    for i, pt in sites.items():
        expected = {reverse[add(pt, v)] for v in DIR if add(pt, v) in reverse}
        if expected != adj[i]:
            return None
    poly = hull(sites.values())
    if len(poly) == 2 and n != 2:
        return None
    total = twice = 0
    for a, b in sides(poly):
        x, y = sub(b, a)
        length = max(abs(x), abs(y), abs(x+y))
        if (x, y) not in {(length*u, length*v) for u, v in DIR}:
            return None
        total += length
        twice += det(a, b)
    if total != steps or twice+total+2 != 2*n:
        return None
    return [sites[i] for i in range(n)]


def root_interval(r, scale):
    z = isqrt((r.numerator*scale*scale)//r.denominator)
    return z, z + int(z*z*r.denominator != r.numerator*scale*scale)


def area_test(pts, p, bits=80):
    """Enclose excess minus the cutoff by integer multiples of 2^(-bits)."""
    scale = 1 << bits
    c = hull(pts)
    a = sum(det(x, y) for x, y in sides(c)) / 2
    lo = (a*scale).__floor__() - 2*(p+1)*scale
    hi = (a*scale).__ceil__() - 2*(p+1)*scale
    for x, y in sides(c):
        l, h = root_interval(norm(sub(x, y)), scale)
        lo += l
        hi += h
    l, h = root_interval(Q(3), scale)
    k = 2*(len(pts)-1) - (p+1)
    lo, hi = lo-max(k*l, k*h), hi-min(k*l, k*h)
    zone = "below" if hi < 0 else "above" if lo > 0 else "equal" if lo == hi else "unresolved"
    return dict(area_window=zone, excess_minus_cutoff_numerators=[lo, hi], denominator=scale)


def recover(rows):
    if not isinstance(rows, list) or len(rows) < 2:
        raise ValueError("Expected a JSON array with two or more centers")
    pts = []
    for pair in rows:
        if not isinstance(pair, (list, tuple)) or len(pair) != 2:
            raise ValueError("Each center must have two rational coordinates")
        pts.append(tuple(Q(x) for x in pair))
    adj = graph(pts)
    p = bound(len(pts))["steps"]
    model = develop(adj, p)
    out = dict(n=len(pts), steps=p, threshold_edges=sum(map(len, adj))//2,
               matches_optimal_lattice_graph=model is not None,
               axial_centers=model, **area_test(pts, p))
    if model is None and out["area_window"] == "below":
        raise ArithmeticError("Check input and proof. Strict-window test failed.")
    return out


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("input", type=argparse.FileType("r"), nargs="?", default=sys.stdin,
                     help="JSON array [[x,y], ...]. Decimals and quoted fractions are exact.")
    args = cli.parse_args()
    try:
        print(json.dumps(recover(json.load(args.input, parse_float=Q)), indent=2))
    except (ValueError, TypeError, ZeroDivisionError, OverflowError) as ex:
        cli.error(str(ex))
