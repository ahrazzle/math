"""Build the explicit counting polynomials and check them by two recurrences."""
import json
from collections import Counter
from fractions import Fraction
from math import comb, factorial, prod
from pathlib import Path
from cores import count, cores, inventory
from incidence import leading, fixed


def newton(values):
    rows = []
    while values:
        rows.append(values[0])
        values = [b-a for a,b in zip(values,values[1:])]
    return rows


def formula(table,d,n):
    q,r = divmod(n-1,d)
    x,e = divmod(q-1,2)
    assert x>=0
    rows = table[str(d)]["rows"][2*r+e]
    return tuple(sum(c*comb(x,i) for i,c in enumerate(rows[k]))
                 for k in ("free","rotations"))


def fixed_from_cores(d,widths):
    """Label the axes on identity terms and orient them independently."""
    from itertools import permutations
    total = Fraction()
    for (cyc,det),h in inventory(d).items():
        if any(k!=1 or s!=1 for k,b,s in cyc):
            continue
        assert det==1
        total += h*2**d*sum(prod(comb(a-1,b-1) for a,(_,b,_) in zip(v,cyc))
                             for v in permutations(widths))
    assert total.denominator==1
    return int(total)


def build(d):
    D = 3*d-3
    rows = []
    for r in range(d):
        for e in range(2):
            values = [count(d,d*(2*x+1+e)+r+1) for x in range(D+1)]
            a,b = (newton(v) for v in zip(*values))
            assert a[D]*factorial(d)*2**d==comb(d,r)*factorial(D)*2**D*leading(d)
            assert b[D]==2*a[D]
            rows.append(dict(r=r,e=e,free=a,rotations=b))
    return dict(cores=dict(sorted(Counter(map(len,cores(d))).items())),
                signatures=len(inventory(d)),rows=rows)


def main():
    profiles = {str(d):build(d) for d in (2,3,4)}
    for d in range(2,5):
        for n in range(d+1,d*32+2):
            assert count(d,n)==formula(profiles,d,n)
        for widths in [(1,)*d,(2,)*d,(3,)*d,tuple(range(1,d+1)),tuple(i*i+2 for i in range(d))]:
            assert fixed_from_cores(d,widths)==fixed(widths)
    # Kurz, Part I Theorem 2, and Part II Sec. II.13.
    for n in range(3,101):
        u,v,h = [(4,0,16),(13,20,32),(4,8,16),(5,8,32)][n%4]
        assert count(2,n)[0]*h==n**3-2*n*n+u*n+v
    for d,free,proper in [
        (3,[1,1,1,2,9,31,48,260,532,381,2035,3652],
           [1,1,1,3,15,50,76,455,1002,752,3999,7091]),
        (4,[1,1,1,2,3,27,165,561],[1,1,1,2,4,40,275,946])]:
        assert list(zip(free,proper))==[count(d,i+1) for i in range(len(free))]
    census = json.loads(Path(__file__).with_name("geometric.json").read_text())["census"]
    for d,values in census.items():
        for n,_,_,a,b in values:
            assert count(int(d),n)==(a,b)
    return dict(profiles=profiles,leading=[leading(d) for d in range(1,13)],
                comparison_width_vectors=15,planar_checks=98,
                published_counts_3D=12,published_counts_4D=8)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    print(json.dumps(main(),indent=2))

