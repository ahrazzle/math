"""Outer layer supplement. Exact scalar margins and exploratory sampled angles."""
from fractions import Fraction as F
from math import acos, pi, sqrt
from itertools import combinations_with_replacement
import json
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from prices import values, q


def margins():
    b = F("0.51")
    s = F("1.733")
    t = F(22,21)
    c = F("1.95")
    z = F(".63")
    m = F(".57")*z
    assert s*s>3 and 2-s+2-c*t/2-((c-b)/2)**2>2*m
    assert (1+F(".23")*z)**2 <= 1+z/2
    assert F("1.25")*F("2.63")*F(".90")<c+2*b
    assert F(".25")/8+s/2 < F(".90")
    assert F(".67")**2*(16-F("2.63")**2)>4
    assert (c-2*b)*(t-F(".67"))<m
    assert 4*(F("1.48")-F(".5")+c)>(s+c*t-m)**2
    assert 2-s-c*t/4-((c/2-b)/2)**2 > -m
    assert 2*(1-F(".67")**2/2)>F("1.25")


def cases():
    sides = sorted(set([2+i/10 for i in range(61)]+[2*sqrt(q),2.63,2*sqrt(2),3.1]))
    s = sqrt(3)
    R = (1+s)/2
    chord = inner = outer = 0
    for a in sides:
        for x,y in combinations_with_replacement(sides,2):
            if not y-x+1e-10<a<x+y-1e-10:
                continue
            J = acos((x*x+y*y-a*a)/(2*x*y))
            H = .57*(min(x-2,.63)+min(y-2,.63))
            M = values(a,x,y,(q,q,q))-s
            want = 1.95*(J-pi/3)
            assert M+2+1e-9 >= want+H
            chord += 1
            if J <= pi/2+1e-12:
                assert M+R*(a-2)+1e-9 >= want+H
                outer += 1
            if J <= pi/3+1e-12:
                assert M+H+1e-9 >= -want
                M2 = values(a,x,y,(2,q,q))-s
                assert M2+H+1e-9 >= -want+(min(a*a/4,2)-1)/s
                inner += 1
    return dict(chord=chord,exposed=outer,inner_both_caps=inner)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("run with assertions enabled")
    margins()
    print(json.dumps(cases(),indent=2))
