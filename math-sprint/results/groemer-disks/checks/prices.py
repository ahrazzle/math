"""Checks of the two angular charges in sections 14 and 15, including the cap change."""
from fractions import Fraction as Fr
from itertools import combinations_with_replacement
from math import acos, cos, pi, sin, sqrt
import json

s = sqrt(3)
beta = 6*(2-s)/pi
q = 2-beta


def margins():
    # Strict rational bounds. The only external decimal bound is 3.14 < pi < 22/7.
    lo = Fr('1.73205')
    rt = Fr('1.4142')
    assert lo**2 < 3 and rt**2 < 2
    assert 2-(2-lo/2)*(4-2*rt) > Fr('0.67')
    assert Fr('0.67')*lo/2 > 2*(2-lo)
    assert 2*rt > 8-3*lo
    assert (2+Fr('.52')**2)**2 < 7
    assert 12**2 > 7*(Fr(22, 7)*2*Fr('.52'))**2


def values(a, b, c, caps):
    s0 = (a+b+c)/2
    area = sqrt(s0*(s0-a)*(s0-b)*(s0-c))
    sides = ((a,b,c),(b,c,a),(c,a,b))
    cot = [(y*y+z*z-x*x)/(4*area) for x,y,z in sides]
    return sum(min(x*x/4,k)*u for x,u,k in zip((a,b,c),cot,caps))


def local_test():
    count = 0
    for c,b,a in combinations_with_replacement([2+i/12 for i in range(61)], 3):
        if a >= b+c-1e-9:
            continue
        z = acos((a*a+b*b-c*c)/(2*a*b))
        assert values(a,b,c,(q,q,q)) + 1e-10 >= s+2*beta*(pi/3-z)
        count += 1
    return count


def pairs():
    # For a fixed shared side and fixed first triangle, test the least costly
    # eligible opposing triangle. Include exact right, equilateral and tied cases.
    sides = [2+i/8 for i in range(29)] + [2*sqrt(2)]
    count = right = obtuse = exposed = 0
    for a in sides:
        rows = []
        for b,c in combinations_with_replacement(sides,2):
            if abs(b-c)+1e-9 < a < b+c-1e-9:
                j = acos((b*b+c*c-a*a)/(2*b*c))
                original = values(a,b,c,(2,q,q))
                other = values(a,b,c,(2,2,2))
                if j <= pi/3 + 1e-11:
                    assert original >= s+2*beta*(pi/3-j)+(min(a*a/4,2)-1)/s-1e-9
                rows.append((j,original,other))
        rows.sort()
        for j,original,_ in rows:
            if j < pi/3-1e-9:
                continue
            want = 2*beta*(j-pi/3)
            if j < pi/2:
                assert original-s+(a-2) >= want-1e-10
                exposed += 1
            valid = [other for i,_,other in rows if i+j <= pi+1e-12]
            if valid:
                assert original+min(valid)-2*s >= want-1e-9
                joint = min(m-2*beta*max(0,pi/3-i) for i,m,_ in rows if i+j <= pi+1e-12)
                assert original+joint-2*s >= want-1e-9
                count += len(valid)
                if j > pi/2+1e-10:
                    obtuse += len(valid)
                if abs(original+min(valid)-2*s-want) <= 1e-10 and j > pi/3+1e-8:
                    assert abs(j-pi/2) < 1e-8
                    right += 1
    assert right and obtuse
    return dict(compatible_pairs=count, obtuse=obtuse,
                exposed=exposed, right_ties=right)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run with assertions enabled")
    margins()
    print(json.dumps(dict(small_angle=local_test(), **pairs()), indent=2))

