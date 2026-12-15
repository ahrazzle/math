"""Exact failures of two tempting local strengthenings and finite checks of cyclic stars."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "outer" / "checks"))
from bounds import L, S, rlo, rhi, qhi, verify_constants


def require(condition):
    if not condition:
        raise ArithmeticError("a control did not behave as predicted")


def failures():
    verify_constants()
    # A pair of side-two right isosceles triangles sharing their hypotenuse.
    # At the marked vertex X, X=pi/4. Only the central edge is in J.
    # The other two prices vanish. The central cotangent is exactly zero.
    deficit = F("1.756") * F(L, 10**20) / 12 - (2 - F(rlo, S))
    require(deficit > F(".191"))
    # Equilateral triangle of side 3.1, all coefficients capped at q.
    # If the plateau were .2825, both other branches would be larger.
    a = F("3.1")
    require(a*a/4 > F(qhi, S))
    require(min(F(".29")*(a-2), F(".105")*(a-3)+F(".276")) > F(".2825"))
    gap = 3 * F(".2825") - (F(qhi, S) - 1) * F(rhi, S)
    require(gap > F(".001"))
    return {"allowance_0.190_fails": True, "plateau_0.2825_fails": True}


def admissible(a, b, c):
    # All triples are cyclic. L cannot touch H. Each L block has >=2 rays.
    # At an M next to H, the other face of rM must have apex L.
    if b == "L":
        return "H" not in (a, c) and "L" in (a, c)
    if b == "H":
        return "L" not in (a, c)
    return "H" not in (a, c) or "L" in (a, c)


def stars():
    # Count rooted words. Keep the first two and last two letters for closure.
    # Track HHH triples (central rays) independently of the number of H rays.
    letters = "LMH"
    states = {(a, b, a, b, (a+b).count("H"), 0, "L" in (a,b)): 1
              for a, b in product(letters, repeat=2)}
    counts = []
    for n in range(3, 33):
        nxt = defaultdict(int)
        for (a, b, x, y, h, k, low), number in states.items():
            for z in letters:
                if admissible(x, y, z):
                    nxt[a,b,y,z,h+(z=="H"),k+(x==y==z=="H"),low or z=="L"] += number
        states = nxt
        if n < 7:
            continue
        total, most = 0, 0
        for (a, b, x, y, h, k, low), number in states.items():
            if not (low and h and admissible(x, y, a) and admissible(y, a, b)):
                continue
            num = k + (x == y == a == "H") + (y == a == b == "H")
            require(h <= n - 4 and num <= max(0, h - 2) and num <= n - 6)
            total += number
            most = max(most, num)
        require(total > 0 and most == n - 6)
        counts.append(total)
    return {"degree_min": 7, "degree_max": 32, "rooted_words": sum(counts),
            "words_at_7": counts[0], "words_at_32": counts[-1],
            "sharp_central_bound_at_each_degree": True}


if __name__ == "__main__":
    print(json.dumps({**failures(), **stars()}, indent=2))
