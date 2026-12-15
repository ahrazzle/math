"""Exact predicted disk-hull minimum and an attaining lattice configuration."""
from math import isqrt, pi, sqrt, cos, tan
import argparse
import json


def bound(n):
    if n < 1:
        raise ValueError("need a positive number of disks")
    h = isqrt(12*n-4)+1
    d = h*h+3-12*n
    u = d
    while u and u % 9 == 0:
        u //= 9
    extra = int(d != u and u % 3 == 2)
    p = h-3+extra
    return dict(n=n, L=h-3, D=d, exceptional=bool(extra), steps=p,
                disk_area=f"pi + {2*p} + {2*(n-1)-p}*sqrt(3)")


def witness(n, p):
    # Search the reduced differences of the cuts. See Kurz, Part II, §II.10.
    d = (p+3)**2+3-12*n
    for t in range(-isqrt(d//3),isqrt(d//3)+1):
        if (p-3*t)%2:
            continue
        sigma = (p-3*t)//2
        s = sigma+t
        for b in range(isqrt((d-3*t*t)//3)+1):
            v = d-3*t*t-3*b*b
            w = isqrt(v)
            if w*w != v or (w-b)%2:
                continue
            a = (w-b)//2
            if a < 0 or (sigma-a-2*b)%3:
                continue
            z = (sigma-a-2*b)//3
            y,x = z+b,z+b+a
            if min(z,t+z) < 0:
                continue
            assert 3*s-x-y-z == p
            assert (s+2)*(s+1)-x*(x+1)-y*(y+1)-z*(z+1) == 2*n
            return s,x,y,z
    raise AssertionError("cut search exhausted")


def centers(cuts):
    # Basis vectors (2,0), (1,sqrt(3)). Truncate at the origin, then the two endpoints.
    s,x,y,z = cuts
    for i in range(s-y+1):
        for j in range(max(0,x-i),min(s-i,s-z)+1):
            yield i,j


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("n",type=int)
    p.add_argument("--centers",action="store_true")
    p.add_argument("--sides",type=int,help="also compute the prediction for k-gons, k divisible by 6 and at least 12")
    args = p.parse_args()
    if args.n < 1:
        p.error("n must be positive")
    out = bound(args.n)
    out["cuts"] = witness(args.n,out["steps"])
    if args.sides is not None:
        k = args.sides
        if k<12 or k%6:
            p.error("use a multiple of six at least 12")
        rho = 1 if k%12==0 else 1/cos(pi/k)
        w = out["steps"]
        factor = "1" if k%12==0 else f"sec(pi/{k})"
        out["cell_units"] = f"1 + ({2*w}*{factor} + {2*(args.n-1)-w}*sqrt(3))/({k}*tan(pi/{k}))"
        out["cell_units_approx"] = 1+(2*w*rho+(2*(args.n-1)-w)*sqrt(3))/(k*tan(pi/k))
    if args.centers:
        out["axial_centers"] = list(centers(out["cuts"]))
        assert len(out["axial_centers"])==args.n
    print(json.dumps(out,indent=2))
