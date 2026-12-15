#!/usr/bin/env python3
"""Exact maps for Kurz II.11 (5). All tuples are given in the paper's order."""
import argparse
import json
from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt


def check(D):
    if not (D > 0 and D%4 in (0,3) and D%9 and D%3 != 2):
        raise ValueError("need D positive, 0 or 3 modulo 4, 0 or 1 modulo 3, and 9 not dividing D")


def size(s):
    t,a,b = s
    return 3*t*t + 4*(a*a+a*b+b*b)


def disc(f):
    a,b,c = f
    return 4*a*c-b*b


def triples(D):
    for t in range(-isqrt(D//3),isqrt(D//3)+1):
        m = D-3*t*t
        if m%4:
            continue
        for b in range(-isqrt(m//3),isqrt(m//3)+1):
            x = isqrt(m-3*b*b)
            if x*x == m-3*b*b:
                for u in ([x,-x] if x else [0]):
                    yield (t,(u-b)//2,b)


def residue(s):
    return (s[1]-s[2])%3


@lru_cache(maxsize=None)
def seed(D,side):
    check(D)
    if side not in (0,1,2) or side**2%3 != D%3:
        raise ValueError("the selected residue must square to D modulo 3")
    for s in triples(D):
        if residue(s)==side and gcd(*s)==1:
            return s
    raise AssertionError("no primitive seed")


def reduced(D):
    for a in range(1,isqrt(D//3)+1):
        for b in range(1-a,a+1):
            c,r = divmod(D+b*b,4*a)
            if r==0 and (a<c or a==c and b>=0):
                yield a,b,c


def reduce_form(f):
    a,b,c = f
    if a<=0 or disc(f)<=0:
        raise ValueError("need a positive definite form")
    while True:
        k = (a-b)//(2*a)
        c += k*(b+a*k)
        b += 2*k*a
        if a<c or a==c and b>=0:
            return a,b,c
        a,b,c = c,-b,a


def bez(a,b):
    x,y,u,v = 1,0,0,1
    while b:
        k,r = divmod(a,b)
        a,b,x,y,u,v = b,r,u,v,x-k*u,y-k*v
    return (a,x,y) if a>=0 else (-a,-x,-y)


def minors(p,q):
    return tuple(p[i]*q[j]-p[j]*q[i] for i,j in combinations(range(4),2))


def basis(w):
    a,b,c,u,v,z = w
    assert a*z-b*v+c*u==0
    e,l,m = bez(a,b)
    g,k,n = bez(e,c)
    if g:
        l,m = l*k,m*k
        p = (g,u*m+v*n,-u*l+z*n,-v*l-z*m)
        q = (0,a//g,b//g,c//g)
    else:
        h,i,j = bez(u,v)
        if h:
            p,q = (0,h,z*j,-z*i),(0,0,u//h,v//h)
        else:
            p,q = (0,0,z,0),(0,0,0,1)
    assert minors(p,q)==w
    return p,q


def plane(r,s):
    if size(r)!=size(s) or residue(r)!=residue(s):
        raise ValueError("incompatible triples")
    t,a,b = r
    T,A,B = s
    j = (a-b-A+B)//3
    return ((t+T)//2, j+A, j+b, j+b-B, j+A-a, (t-T)//2)


def sides(w):
    x,y,z,u,v,h = w
    return (x+h,y-v,z+u+v),(x-h,y+u+v,z-u)


def mul(p,q):
    x,y,u,v = p
    a,b,c,d = q
    return (x*a-y*b-(u+v)*c-v*d, x*b+y*a+y*b-u*d+v*c,
            (x+y)*c+y*d+u*a-v*b, x*d-y*c+u*b+v*a+v*b)


def norm(p):
    x,y,u,v = p
    return x*x+x*y+y*y+u*u+u*v+v*v


def bar(p):
    x,y,u,v = p
    return x+y,-y,-u,-v


def shape(p,q):
    a,c = norm(p),norm(q)
    b = norm(tuple(x+y for x,y in zip(p,q)))-a-c
    return a,b,c


def nearest(x,y,d):
    # Round the second coefficient, then compensate for the cross term.
    b = (2*y+d)//(2*d)
    a = (2*x+y-d*b+d)//(2*d)
    return a,b


def rgcd(p,q):
    while (d:=norm(q)):
        x,y,u,v = mul(p,bar(q))
        a = nearest(x,y,d)+nearest(u,v,d)
        r = tuple(i-j for i,j in zip(p,mul(a,q)))
        assert norm(r)<d
        p,q = q,r
    return p


def frame(r,f):
    if gcd(*r)!=1 or size(r)!=disc(f):
        raise ValueError("need primitive seed of the specified size")
    t,a,b = r
    A,B,C = f
    if A<=0:
        raise ValueError("need A positive")
    m = ((B-t)//2,t,a,b)
    p = rgcd((A,0,0,0),bar(m))
    q = tuple(x//A for x in mul(p,m))
    assert mul(bar(p),q)==m and shape(p,q)==f
    return p,q


UNITS = [q for q in product(range(-1,2),repeat=4) if norm(q)==1]


def orbit(s):
    return sorted({mul(mul(u,(0,*s)),bar(u))[1:] for u in UNITS})


def decode(r,s):
    p,q = basis(plane(r,s))
    assert sides(minors(p,q))==(r,s)
    return reduce_form(shape(p,q))


def encode(r,f):
    p,q = frame(r,f)
    x,s = sides(minors(p,q))
    assert x==r
    return orbit(s)


def hexagon(h,s):
    t,a,b = s
    D = size(s)
    if (h*h+3-D)%12 or (h-3-3*t)%2:
        raise ValueError("incompatible half-perimeter")
    sigma = (h-3-3*t)//2
    Z,r = divmod(sigma-a-2*b,3)
    if r:
        raise ValueError("need a-b congruent to -h mod 3")
    Y = Z+b
    X = Y+a
    S = sigma+t
    lengths = (X,t+Z,Y,t+X,Z,t+Y)
    return dict(h=h,n=(h*h+3-D)//12,cuts=[S,X,Y,Z],sides=lengths,feasible=min(lengths)>=0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='mode',required=True)
    for op,keys in [('decode','tab'),('encode','ABC'),('classes',['D'])]:
        cmd = sub.add_parser(op)
        for k in keys:
            cmd.add_argument(k,type=int)
        cmd.add_argument('--h',type=int,help="half-perimeter to use for the lattice hexagons")
        if op!='decode':
            cmd.add_argument('--side',type=int,choices=(0,1,2),help="value of a-b mod 3")
    args = parser.parse_args()
    try:
        if args.mode=='decode':
            s = args.t,args.a,args.b
            D,side = size(s),residue(s)
            r = seed(D,side)
            f = decode(r,s)
            P,Q = basis(plane(r,s))
            data = dict(triple=s,minors=minors(P,Q),basis=[P,Q],form=shape(P,Q),
                        reduced=f,orbit=encode(r,f))
            if args.h is not None:
                data['hexagon'] = hexagon(args.h,s)
        else:
            if args.mode=='encode':
                given = args.A,args.B,args.C
                D = disc(given)
                if given[0]<=0:
                    raise ValueError("need A positive")
            else:
                D = args.D
            side = args.side
            if side is None:
                side = (-args.h)%3 if args.h is not None else D%3
            r = seed(D,side)
            rows = []
            for f in ([given] if args.mode=='encode' else reduced(D)):
                values = encode(r,f)
                row = dict(form=f,reduced=reduce_form(f),triples=values,
                           automorphisms=12//len(values))
                if args.h is not None:
                    row['hexagons'] = [hexagon(args.h,s) for s in values]
                rows.append(row)
            data = dict(classes=rows,count=sum(len(row['triples']) for row in rows))
        print(json.dumps(dict(D=D,side=side,seed=r,**data),indent=2))
    except ValueError as err:
        parser.error(str(err))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("enable Python assertions")
    main()
