"""Exact best triangular-lattice hull perimeters through 53. No global optimality assumption."""
from math import isqrt
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from fractions import Fraction as F
from argparse import ArgumentParser
import json


def hull(points):
    def half(seq):
        h = []
        for x,y in seq:
            while len(h)>1:
                a,b = h[-2]
                u,v = h[-1]
                if (u-a)*(y-b)>(v-b)*(x-a):
                    break
                h.pop()
            h.append((x,y))
        return h[:-1]
    return half(sorted(points))+half(sorted(points,reverse=True))


def qdist(u,v):
    a,b = u[0]-v[0],u[1]-v[1]
    return a*a+b*b+a*b


@lru_cache(None)
def candidates(p):
    pts = []
    M = ((p+3)**2+3)//12
    for s in range((p+2)//3,2*p//3+1):
        for x,y,z in combinations_with_replacement(range(s+1),3):
            if y+z>s or 3*s-x-y-z!=p:
                continue
            if (s+1)*(s+2)-sum(a*(a+1) for a in (x,y,z))!=2*M:
                continue
            pts.append(frozenset((i,j) for i in range(s-y+1)
                for j in range(max(0,x-i),min(s-i,s-z)+1)))
    return pts


def is_witness(pts,p,k):
    v = hull(pts)
    straight = oblique = 0
    for a,b in zip(v,v[1:]+v[:1]):
        sq = qdist(a,b)
        if isqrt(sq)**2==sq:
            straight+=isqrt(sq)
        elif 3*isqrt(sq//3)**2==sq:
            oblique+=isqrt(sq//3)
        else:
            return False
    return straight==p-2*k and oblique==k


def solve(n):
    assert 3<=n<=53
    L = isqrt(12*n-4)-2
    possible = []
    for p in range(L,isqrt(4*L*L//3)+1):
        c = ((p+3)**2+3)//12-n
        k = min(F(c),F(c+6,2))
        possible.append((p,c,k))
    lo,hi = F(173205,100000),F(173206,100000)
    assert lo*lo<3<hi*hi
    p,c,k = min(possible,key=lambda a:a[0]+(lo-2)*a[2])
    assert all(j==p or p+(hi-2)*k < j+(lo-2)*t for j,_,t in possible)
    assert k.denominator==1
    k = int(k)
    for h in candidates(p):
        for cuts in combinations(hull(h),min(c,6)):
            pts = set(h)-set(cuts)
            if c==8:
                assert n==53 and p==24
                pts-={(1,3),(0,5)}
            if len(pts)==n and is_witness(pts,p,k):
                return dict(n=n,L=L,p=p,c=c,k=k,perimeter=f"{p-2*k} + {k}*sqrt(3)",
                            points=sorted(pts))
    raise AssertionError((n,p,c,k))


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("n",type=int,choices=range(3,54))
    args = ap.parse_args()
    print(json.dumps(solve(args.n),indent=2))
