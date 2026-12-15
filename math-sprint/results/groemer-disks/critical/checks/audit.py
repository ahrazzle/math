"""Exact checks for the data, the two analytic ends of the cover, and invalid variants."""

from fractions import Fraction as F
from pathlib import Path
import sys
import re
import json

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[1] / "outer" / "checks"))
from bounds import verify_constants, L


def check(b):
    if not b:
        raise ArithmeticError("audit condition failed")


verify_constants()
pi0, pi1 = F(L, 10**20), F(L + 1, 10**20)
check(F("3.141592653") < pi0 < pi1 < F("3.141592654"))
low, high = F("1.73205080756"), F("1.73205080757")
check(low**2 < 3 < high**2)
check(F("1.488254") < 2 - 6 * (2 - low) / pi0)
check(2 - 6 * (2 - high) / pi1 < F("1.488255"))
table = [
    [int(t) for t in l.split()] for l in (here / "prices.txt").read_text().splitlines()
]
source = (here.parent / "paper/main.tex").read_text()
match = [
    [int(v) for v in line.split("&")]
    for line in re.findall(r"^(\d{7}(?: & \d+){5}) ", source, re.M)
]
check(match == table and len(table) == 28)
check(table[0] == [2000000, 0, 0, 0, 0, 990000])
check(table[-1][0] == 4500000)
for x, p, T, Z, W, s in table:
    check(0 <= min(p, T, W, Z) and max(p, T) <= 1400000 and max(Z, W) <= 2600000)
    check(Z * 1000 <= 1366 * (x - 2000000) and 660000 <= s <= 1000000)
for a, b in zip(table, table[1:]):
    check(a[0] < b[0] and all(a[i] <= b[i] for i in range(1, 5)))

# If u is the smallest angle, the surplus exceeds 0.41/u - sqrt(3).
check(F("1.312") ** 2 > F("1.72") and F(".812") ** 2 < F(".66"))
check(25 * F(".41") - high > F("8.51"))
check(F("2.606") * (2 * pi1 / 3) + F(".095") * pi1 / 3 + F("2.8") < F("8.37"))

# On the cube, cosine lies between (8-h^2)/8 and 1-2/h^2.
h = F("2.005")
u, v = (8 - h * h) / 8, 1 - 2 / (h * h)
check(F(".573") ** 2 < u * u / (1 - u * u) < v * v / (1 - v * v) < F(".582") ** 2)
check(2 * F(".573") / h > F(".57"))
check(h * h / 4 - F(".99") < F(".016") and table[1][5] == 990000)
p, T, Z, W = [F(table[1][i], table[1][0] - table[0][0]) for i in range(1, 5)]
check([p, T, Z, W] == list(map(F, [".22215", ".24979", ".98066", "1.00829"])))
c = F("2.605085")
d = F("2.7") - c
B = F(".34")
z = F(0)
# Unsubsidized residual is S + a*(A-tau) + b*(Y-tau) + prices.
# Each entry after the two angular coefficients is a signed price slope.
slopes = [
    (-c, z, Z, -p, -p),
    (c, z, -Z, p, p),
    (-c, d, W, -T, -p),
    (c, d, -W, T, p),
    (d - c, z, Z, -T, -T),
    (c, z, -B, p, p),
    (-F("1.022"), z, B, z, z),
    (F("1.022"), z, -B, z, z),
    (F("1.96"), z, -B, F(".57"), F(".57")),
]


def bound(t, opposite):
    l, r = (F(".57"), F(".582")) if opposite else (F("-.291"), F("-.285"))
    return min(t * l, t * r)


margin = min(
    F(".573") + bound(a, j == 0) + bound(b, j == 2) + rise
    for a, b, *m in slopes
    for j, rise in enumerate(m)
)
check(margin > 0)
check(
    F(".258") > F(".016") * F(".582") + F(".0017") + F("2.7") * F("1.164") * F(".005")
)

# Two failures. At sides (2.8,2,2), Q<=2-sqrt(3)<B(2.8).
# At legs 2 and a central hypotenuse with zero cotangent, the other
# prices vanish. An allowance of .43 cannot cover a tip at pi/4.
check(2 - low < F(".34") * F(".8") and F("2.8") ** 2 < 8)
check(F("2.7") * pi0 / 12 - (2 - low) > F(".43"))
check((c + F("1.022")) * pi1 / 3 - 2 * F(".448") < 3)
check(F("3.722") * pi0 / 3 - 2 * F(".448") > F("3.0016"))
check(F("1.96") * pi0 / 3 - 2 * F(".258") > F("1.5"))
print(
    json.dumps(
        {
            "knots": len(table),
            "derivatives": len(slopes) * 3,
            "smallest_slope_bound": str(margin),
            "false_variants": 3,
            "marked_margin_above": "0.0016",
        },
        indent=2,
    )
)
