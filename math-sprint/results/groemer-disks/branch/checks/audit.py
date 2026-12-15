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
    [int(t) for t in l.split()] for l in (here.parents[1] / "critical/checks/prices.txt").read_text().splitlines()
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
    (-F("1.96"), z, F("1.08"), -F(".57"), -F(".57")),
    (F("1.96"), z, -F("1.08"), F(".57"), F(".57")),
    (-F("1.92"), z, F("1.366"), -F(".57"), -F(".57")),
    (-F("1.92"), F("1.4"), F("1.366"), -F(".36"), -F(".57")),
]
# In the positive-parts estimate, subtract 1.4*(tau-X) or 1.4*(tau-Y)
# on an arbitrary subset.  X-tau = -(A-tau)-(Y-tau).
for x0 in [z, F("1.4")]:
    for y0 in [z, F("1.4")]:
        slopes.append((-F("1.022")-x0, y0-x0, F("1.366"), z, z))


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

# Allowances on the small cube. All possible cap losses are included.
check(F(".156")>2*F(".016")*F(".582")+F(".0017")+F("3.32")*F("1.164")*F(".005"))
check(max(row[5] for row in table)<=990000)

# The common cap. On [2,2.08]^3 bound cosine, sine and angle derivatives.
h = F("2.08")
l0,h0 = (8-h*h)/8, 1-2/(h*h)
check(F(".50")**2 < l0*l0/(1-l0*l0) < h0*h0/(1-h0*h0) < F(".66")**2)
check(1-h0*h0 > F(".83")**2 and 1/(2*F(".83")) < F(".61"))
check((F("1.52")+F(".94"))**2 < 4*F("1.52"))
check(F(".52")*low > 3*F(".294"))
cc = F(".963")
check(F(".5")+F(".6")-F(".94")*cc>0)
check(F(".5")-F(".29")+cc*(F(".50")/h-F(".33"))>0)
check(F(".5")-F(".6")+cc*F(".50")/h>0)
check(F(".5")+F(".29")-2*cc*F(".33")>0)

# At angles in [0,pi/2], alternating truncation at degrees 19 and 18 is low.
from math import factorial, isqrt
def trig(x, parity, n):
    return sum((-1)**i*x**(2*i+parity)/factorial(2*i+parity) for i in range(n+1))

def sinlo(x):
    return trig(x,1,9)

def coslo(x):
    return trig(x,0,9)

def coshi(x):
    return trig(x,0,10)

def sqrtlo(x):
    return F(isqrt(x*10**32),10**16)

def sqrthi(x):
    return sqrtlo(x)+F(1,10**16)

def profile(d, r):
    return 2*sinlo(pi0*d/180)-4*r*(1-coslo(pi1*d/360))

Rlo, Rhi = (1+low)/2, (1+high)/2
top=F("1.37")
a=2*top-low
w=high-top*(4-2*high)
eta=F(".0015")
check(w<F(".998") and low-top*(4-2*low)>F(".997"))
check(w+eta - (4*(2-high)-a)<F(".9356"))
v=F("38.25")
check(profile(v,top)>F(".9357")>F("1.4")*pi1*v/180)
check(profile(66,top)>F(".943"))
check(profile(90,top)>F(".39494"))
check(2-top*(4-2*sqrthi(2))<F(".395"))
check(2*sqrtlo(2)-top*(2+2*sqrthi(2)-sqrtlo(12))>F(".959"))
check(sqrtlo(2)*profile(66,top)>F(".959"))
check(4*sqrthi(2)*coshi(33*pi0/180)<F("4.75"))
check(coshi(66*pi0/180) < F(".446")*sinlo(66*pi0/180))
check(Rlo-F("4.75")*F(".446")/2 > F(".306"))
check(F(".588")/sqrthi(2)+F(".306")/high>F(".57"))
check(F("1.488254")-1>F(".588")*(2*sqrthi(2)-2))
check(12*(2-low)/pi0<F("1.024"))
for d in [66,90]:
    delta = (120-d)*pi1/180
    g = 1 + profile(d,Rhi)
    check(g>F("1.92")*delta and g>F("1.024")*delta+F(".85"))
    check(g-F("1.022")*delta+pi0*d/720-F(".312")>F(".94"))
check(F(".963")*pi0/3>a+F(".0004"))
check(F("1.022")*pi0/3>a+F(".062"))
check(F("1.92")*pi0/3>a+F("1.002"))
check(F("1.4")*pi0/3-F(".988")>F(".478"))
check(F("1.96")*pi0/3-F(".516")>a+F(".52"))
check(F("3.722")*pi0/3-F(".882")>F("3.01566"))
check(2*a+w+eta < F("3.01527"))
check(F("3.722")*pi1/3-F(".896")<F("3.002"))
check(a+w+eta<F("2.008")<8*(2-high))
# The strengthened 2.70 edge test and normalized gap bounds.
h=F("2.70")
check(h*h*(16-h*h)>16*F("1.992")**2)
check(F(".603")+2*high-F("1.992")<F("2.076")<h*sinlo(pi0*51/180))
check(F(".603")+2*high-2*F("1.992")<F(".084")<(2-high)/3)
check(F("1.16")*pi0/3>F("1.21"))
check(2*(w-F(".39494"))<F("1.206"))
check(F(".39494")*low>F(".683") and F(".39494")*sqrtlo(2)>F(".558"))
check(F(".683")+F(".315")+F("1.21")*(F(".34")-F(".315")/F(".997"))>w)
check(F(".558")+F(".39494")+F("1.21")*F(".06")>w)
# Negative controls for the old price and an overly low allowance.
t=F(161,800)
need=cc*(pi0/6+t+t**3/6)-(1922-161*F("1.52"))/sqrtlo(800**2-161**2)+low
check(need>F(".2909"))
check(F("2.7")*pi0/12-(2-low)>F(".4389"))
print(json.dumps({"knots":len(table),"derivatives":len(slopes)*3,
                  "smallest_slope_bound":str(margin),"failed_variants":4,
                  "trim_budget_below":"0.9356","marked_margin_above":"0.00039",
                  "short_walk_gap":"0.0015"},indent=2))

