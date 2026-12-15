"""Exact order tests, then numerical witnesses for the sharp bound."""
from fractions import Fraction
from itertools import combinations
import json
from math import atan, pi, prod, sqrt, tan
from random import Random


def det(rows):
    if len(rows)==1:
        return rows[0][0]
    return sum((-1)**i*v*det([r[:i]+r[i+1:] for r in rows[1:]])
               for i,v in enumerate(rows[0]) if v)


def minors(cols):
    return [det(list(t)) for t in combinations(cols,len(cols)-2)]


def orient(cols,g):
    n = len(g)
    m = next(i for i in range(n+1) if all(x+i*y or not(x or y) for x,y in g))
    rows = []
    for col,(x,y) in zip(cols,g):
        X = x+m*y
        sign = -1 if X<0 else 1
        rows.append((X==0,Fraction(y,X) if X else 0,[sign*z for z in col]))
    rows.sort(key=lambda t:t[:2])
    ordered = [[(-1)**i*x for x in row[2]] for i,row in enumerate(rows)]
    ds = minors(ordered)
    assert (min(ds)>=0 or max(ds)<=0) and sum(map(abs,ds))>0


def exact(rng):
    count = 0
    for d in range(2,7):
        for _ in range(32):
            u,v = [[rng.randint(-2,2) for j in range(d)] for k in range(2)]
            cols = [[int(i==j) for i in range(d)] for j in range(d)]+[u,v]
            g = list(zip(u,v))+[(-1,0),(0,-1)]
            orient(cols,g)
            count += 1
    return count


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def example(w):
    n,d = len(w),len(w)-2
    lo,hi = 0,sum(w)
    for _ in range(90):
        s = (lo+hi)/2
        if sum(atan(t/s) for t in w)>pi/2:
            lo = s
        else:
            hi = s
    f,z = 1,[]
    for t in w:
        x = f/(1j*s+t)
        z.append(sqrt(t)*x)
        f -= 2*t*x
    assert abs(f+1)<1e-11
    U = []
    for v in [[p.real for p in z],[p.imag for p in z]]+[
            [float(i==j) for i in range(n)] for j in range(n)]:
        for u in U:
            c = dot(u,v)
            v = [x-c*y for x,y in zip(v,u)]
        r = sqrt(dot(v,v))
        if r>1e-8:
            U.append([x/r for x in v])
        if len(U)==n:
            break
    assert len(U)==n
    cols = [[u[j]/sqrt(t) for u in U[2:]] for j,t in enumerate(w)]
    lengths = [sqrt(dot(c,c)) for c in cols]
    assert abs(sum(t*l*l for t,l in zip(w,lengths))-d)<1e-9
    actual = sum(map(abs,minors(cols)))
    predicted = s/sqrt(prod(w))
    assert abs(actual/predicted-1)<1e-9
    if len(set(w))==1:
        assert all(abs(l-1)<1e-9 for l in lengths)
        assert abs(actual-(n/d)**(d/2)/tan(pi/(2*n)))<1e-8


def main():
    rng = Random(19)
    count = exact(rng)
    tests = 0
    for d in range(2,7):
        example([d/(d+2)]*(d+2))
        for _ in range(8):
            example([rng.uniform(0.1,2) for j in range(d+2)])
            tests += 1
    return dict(exact_order_tests=count,unit_length_frames=5,unequal_length_frames=tests)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Python assertions required")
    print(json.dumps(main(),indent=2))
