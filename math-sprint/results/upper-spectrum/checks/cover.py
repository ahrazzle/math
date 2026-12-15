"""Finite part of the upper-spectrum proof. Python 3.9+, integer arithmetic."""
from math import isqrt, lcm
import json


def max_t(n):
    q,r = divmod(n+8,3)
    return q**(3-r)*(q+1)**r


def threshold(n):
    a = n//12
    return 6*(a+1)**2*(n-8*a-10)-6*n


def bands(n):
    for B in range(6,n-4):
        S = n+2-B
        K = isqrt(S-2)+1
        if K <= S//2 and K>=3:
            yield B*(K+2)*(S-K+4), B*(S//2+3)*((S+1)//2+3), B


def check(n):
    lo = threshold(n)+9*(n+2)
    hi = max_t(n)
    todo = list(bands(n))
    end = {lo,hi+1}
    for a,b,_ in todo:
        end.update(x for x in (a,b+1) if lo<x<=hi)
    endpoints = sorted(end)
    short = 0
    for L,R in zip(endpoints,endpoints[1:]):
        active = [B for a,b,B in todo if a<=L and R-1<=b]
        assert active,(n,L,R)
        if lcm(*(B for B in active if B%2==0))>R+1:
            continue
        # Check only the two possible missing classes for the first band.
        B = active[0]
        for r in (1,2):
            for T in range(L+(-r-L)%B,R,B):
                short += 1
                # The cyclic tree gives the first two gaps at each band top.
                assert any((-T)%D not in (1,2) or
                           D*((n+8-D)//2)*((n+9-D)//2)-T in (1,2)
                           for D in active),(n,T,active)
    return len(endpoints)-1,short,hi-lo+1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("assertions required")
    out = [check(n) for n in range(144,512)]
    print(json.dumps(dict(first=144,last=511,intervals=sum(x[0] for x in out),
                          residual_tests=sum(x[1] for x in out),
                          covered_pairs=sum(x[2] for x in out)),indent=2))
