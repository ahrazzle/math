"""Section 20. Independent small frames and exact dodecagon enumeration.

Every coordinate, determinant and support value lies in Z[sqrt(3)].
No floating-point order test. Translations are quotiented out. Every animal
with >=2 cells can be rotated so that one contact is horizontal.
"""
from collections import Counter
from functools import cmp_to_key, lru_cache
from itertools import combinations
import json
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from second import second


def sign(a):
    x,y = a
    if x>=0 and y>=0:
        return int(x+y>0)
    if x<=0 and y<=0:
        return -1
    return (1 if x>0 else -1)*(1 if x*x > 3*y*y else -1)


def minus(a,b):
    return a[0]-b[0],a[1]-b[1]


def plus(a,b):
    return a[0]+b[0],a[1]+b[1]


def mul(a,b):
    x,y = a
    u,v = b
    return x*u+3*y*v,x*v+u*y


def add(p,q):
    return plus(p[0],q[0]),plus(p[1],q[1])


def sub(p,q):
    return minus(p[0],q[0]),minus(p[1],q[1])


def det(p,q):
    return minus(mul(p[0],q[1]),mul(p[1],q[0]))


def dot(p,q):
    return plus(mul(p[0],q[0]),mul(p[1],q[1]))


def orbit(p,Q):
    # Sign changes and interchange of the coordinates.
    for x in (p,(-p[0],-p[1])):
        for y in (Q,(-Q[0],-Q[1])):
            yield x,y
            yield y,x


O = (0,0),(0,0)
E = (2,0),(0,0)
steps = set(orbit(*E)) | set(orbit((1,0),(0,1)))
verts = set(orbit((1,0),(2,-1))) | set(orbit((-1,1),(-1,1)))
assert len(steps)==len(verts)==12


@lru_cache(None)
def allowed(d):
    # Disjoint interiors iff the displacement is outside int(2K).
    return any(sign(minus(dot(d,v),(4,0)))>=0 for v in steps)


def compare(p,q):
    a,b=sub(p,q)
    return sign(a) or sign(b)


def hull(A):
    def half(seq):
        a=[]
        for p in seq:
            while len(a)>1 and sign(det(sub(a[-1],a[-2]),sub(p,a[-1])))<=0:
                a.pop()
            a.append(p)
        return a[:-1]
    p=sorted(A,key=cmp_to_key(compare))
    return half(p)+half(reversed(p))


@lru_cache(None)
def weight(e):
    return max((det(e,v) for v in verts),key=cmp_to_key(lambda x,y:sign(minus(x,y))))


def cost(A):
    # Twice the area, omitting twice the common area of one cell.
    c=(0,0)
    p=hull(A)
    for x,y in zip(p,p[1:]+p[:1]):
        w=weight(sub(y,x))
        c=plus(c,plus(det(x,y),plus(w,w)))
    return c


def grow(animals):
    out=set()
    for a in animals:
        candidates={add(p,v) for p in a for v in steps}-set(a)
        for q in candidates:
            if all(allowed(sub(p,q)) for p in a):
                new=(*a,q)
                # A lexicographic order on the four integer coefficients is
                # translation invariant. It need not be Euclidean.
                o=min(new)
                out.add(tuple(sorted(sub(t,o) for t in new)))
    return out


def census():
    assert second(2)["second_dodecagon_area"] is None
    animals={(O,E)}
    rows=[]
    for n in range(3,7):
        animals=grow(animals)
        values=Counter(cost(a) for a in animals)
        order=sorted(values,key=cmp_to_key(lambda a,b:sign(minus(a,b))))
        record=second(n,True)
        p=record["best_steps"]
        b=p+record["units"]
        assert order[:2]==[(4*i,4*(n-1)-2*i) for i in (p,b)]
        if n>=4:
            square=tuple((tuple(x),tuple(y)) for x,y in record["square"]["centers"])
            assert len(set(square))==n and cost(square)==order[1]
            assert all(allowed(sub(x,y)) for x,y in combinations(square,2))
            assert sum(sub(x,y) in steps for x,y in combinations(square,2))==2*n-4
            assert sum(sign(minus(dot(sub(x,y),sub(x,y)),(8,0)))<0
                       for x,y in combinations(square,2))==2*n-4
        # The second configurations must have one square or be collinear.
        winners=[a for a in animals if cost(a)==order[1]]
        for a in winners:
            if len(hull(a))==2:
                assert n<=4
            else:
                assert n>=4
                assert any(set((x,add(x,u),add(x,v),add(add(x,u),v))).issubset(a)
                           for x in a for u in steps for v in steps if dot(u,v)==(0,0))
        rows.append(dict(n=n,animals=len(animals),distinct_costs=len(values),
                         second_examples=len(winners),first_two=order[:2]))
    return rows


def frame_table():
    counts={n:set() for n in range(3,14)}
    for Q in range(13):
        for P in range(Q+1):
            for h in range(P+1):
                for l in range(h+1):
                    # Count the points by rows independently of the area formula.
                    n=sum(min(Q,P+Q-h-i)-max(0,l-i)+1 for i in range(P+1))
                    if n in counts:
                        b=sum((l,P-l,Q-h,h,P-h,Q-l))
                        counts[n].add(b)
    table=[]
    for n,C in counts.items():
        x,y=sorted(C)[:2]
        rec=second(n,True)
        assert rec["best_steps"]==x
        assert rec["units"]==(2 if 4<=n<=6 else y-x)
        assert rec["second_steps"]==(None if 5<=n<=6 else y)
        for key,B in [("minimum",x),("second",y)]:
            if key not in rec:
                assert n in (5,6)
                continue
            sites=rec[key]["centers"]
            assert len(set(sites))==n
            A=tuple(((2*i+j,0),(0,j)) for i,j in sites)
            assert cost(A)==(4*B,4*(n-1)-2*B)
            assert sum(sub(p,q) in steps for p,q in combinations(A,2))==3*n-3-B
        table.append([n,x,y,rec["units"]])
    assert table[-1]==[13,10,13,3]
    return table


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("run with assertions enabled")
    print(json.dumps(dict(table=frame_table(),exact_animals=census()),indent=2))
