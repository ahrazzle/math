"""Exact tests of the recovery algorithm, including inputs at the boundary."""
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
from pathlib import Path
from random import Random
import json
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root))
from minimum import bound, centers, witness
from recover import graph, norm, recover, sub


def demo(n, seed):
    rng = Random(seed)
    ref = list(centers(witness(n, bound(n)["steps"])))
    rng.shuffle(ref)
    unit = 10**8
    rise = isqrt(3*unit**2)+1
    pts = []
    for i, j in ref:
        x = (2*i+j)*(unit+25)+rng.randint(-8, 8)
        y = j*(rise+45)+rng.randint(-8, 8)
        pts.append([str(Q(x, unit)), str(Q(y, unit))])
    return pts, ref


def test():
    if not __debug__:
        raise SystemExit("run with assertions enabled")
    assert recover([[0, 0], [2, 0]])["matches_optimal_lattice_graph"]
    chain = recover([[0, 0], [2, 0], [4, 0]])
    assert not chain["matches_optimal_lattice_graph"]
    assert chain["excess_minus_cutoff_numerators"] == [0, 0]
    triplet = recover([[0, 0], [2, 0], [1, "7/4"]])
    assert triplet["area_window"] == "below"
    assert triplet["matches_optimal_lattice_graph"]
    square = recover([[0, 0], [2, 0], [2, 2], [0, 2]])
    assert square["threshold_edges"] == 4
    assert not square["matches_optimal_lattice_graph"]
    assert square["area_window"] == "above"
    above = recover([[0, 0], [Q(5, 2), 0]])
    assert above["area_window"] == "above" and above["matches_optimal_lattice_graph"]
    try:
        recover([[-2, -2], ["-1/100", -2]])
    except ValueError as ex:
        assert "overlap" in str(ex)
    else:
        raise AssertionError("accepted an overlap")
    count = pairs = exceptional = 0
    for n in [*range(2, 52), 61, 89, 121, 163, 217, 271, 331, 500]:
        for seed in (4, 98, 109):
            pts, ref = demo(n, seed)
            ans = recover(pts)
            assert ans["area_window"] == "below"
            assert ans["matches_optimal_lattice_graph"]
            got = ans["axial_centers"]
            count += 1
            exceptional += int(bound(n)["exceptional"])
            for i, j in combinations(range(n), 2):
                a, b = sub(got[i], got[j])
                x, y = sub(ref[i], ref[j])
                assert a*a+a*b+b*b == x*x+x*y+y*y
                pairs += 1
            if n <= 20:
                parsed = [tuple(map(Q, pair)) for pair in pts]
                adj = graph(parsed)
                for i, j in combinations(range(n), 2):
                    assert (j in adj[i]) == (norm(sub(parsed[i], parsed[j])) < 8)
    points = demo(121, 4)[0]
    assert points == json.loads((root/"near121.json").read_text())
    return dict(shuffled_inputs=count, exceptional_inputs=exceptional,
                squared_distances=pairs, chain_excess_equals_cutoff=True,
                square_threshold_edges=square["threshold_edges"],
                demonstration=recover(points)["excess_minus_cutoff_numerators"])


if __name__ == "__main__":
    print(json.dumps(test(), indent=2))
