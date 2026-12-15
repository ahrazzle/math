"""Exact finite proof for the lower sixfold volumes of the interval theorem."""
from itertools import combinations, product
from pathlib import Path
from math import gcd, prod
import json


def connected(cells):
    todo = set(cells)
    stack = [todo.pop()]
    while stack:
        p = stack.pop()
        for j in range(3):
            for step in (-1,1):
                q = p[:j]+(p[j]+step,)+p[j+1:]
                if q in todo:
                    todo.remove(q)
                    stack.append(q)
    return not todo


def area2(pts):
    def chain(seq):
        out = []
        for x,y in seq:
            while len(out)>=2:
                a,b = out[-2]
                c,d = out[-1]
                if (c-a)*(y-b)>(d-b)*(x-a):
                    break
                out.pop()
            out.append((x,y))
        return out[:-1]
    p = sorted(set(pts))
    p = chain(p)+chain(reversed(p))
    return sum(a*d-b*c for (a,b),(c,d) in zip(p,p[1:]+p[:1]))


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def measure(pts):
    # Enumerate each supporting plane once, then sum signed pyramid volumes.
    total = 0
    used = set()
    for a,b,c in combinations(pts,3):
        x,y,z = (v-u for u,v in zip(a,b))
        r,s,t = (v-u for u,v in zip(a,c))
        n = (y*t-z*s,z*r-x*t,x*s-y*r)
        g = gcd(*n)
        if g==0:
            continue
        n = tuple(v//g for v in n)
        d = dot(n,a)
        if d==0:
            continue
        ds = [dot(n,p)-d for p in pts]
        if min(ds)<0<max(ds):
            continue
        if max(ds)>0:
            d,n = -d,tuple(-v for v in n)
        if (n,d) in used:
            continue
        used.add((n,d))
        j = next(i for i,v in enumerate(n) if v)
        face2 = area2(p[:j]+p[j+1:] for p,k in zip(pts,ds) if k==0)
        assert (face2*d)%abs(n[j])==0
        total += face2*d//abs(n[j])
    for j in range(3):
        total += 3*area2(p[:j]+p[j+1:] for p in pts)
    return total + 6*(1+sum(max(col)-min(col) for col in zip(*pts)))


def top(n):
    return prod((n+8+i)//3 for i in range(3))-3*n-18


def reach(a,b,c):
    p = a-1
    return sum((1+(c-1)*x//a)*max(1,b*(p-x)//p) for x in range(a))


def trees(s,register):
    # s is the size of the generating tree. Bit T represents sixfold volume T.
    for a in range(2,s-3):
        for c in range(2,s-a-1):
            b = s-1-a-c
            T = (a+3)*(b+3)*(c+3)-3*s-18
            if b>=2 and c>=3 and (a-1)*(b-1)*(c-2)>=2:
                L = min(a-3,b-2,c-3)
                register((L+1)*(L+2)*(L+3)//6,7<<(T-2))
            else:
                register(s,1<<T)
            p,d,B = a-1,c-1,b+3
            k = p*d//a
            extra = (p*d+p+1+gcd(a,d))//2+1-(a+d+1)
            # From the lowest value add all multiples of B up to kB
            # and all offsets from 0 through b. The bit blocks do not overlap.
            last = T-3-k*B-b
            blocks = ((1<<(B*(k+1)))-1)//((1<<B)-1)
            register(max(s+extra,reach(a,b,c)),(((1<<(b+1))-1)*blocks)<<last)


def uncovered():
    Q = top(74)
    high = (Q+281)//24
    seen = [0]*(high+1)
    total = 0
    todo = set()
    for n in range(7,high+1):
        if n<=74:
            def register(large,bits):
                seen[min(high,max(large,n))] |= bits
            trees(n,register)
        if n<12:
            continue
        l,h = max(6*n+20,24*n-281), min(top(n),Q)
        if h<l:
            continue
        total += h-l+1
        mask = ((1<<(h-l+1))-1)<<l
        for j in range(n,high+1):
            mask &= ~seen[j]
        while mask:
            topbit = mask.bit_length()-1
            todo.add((n,topbit-6*n))
            mask ^= 1<<topbit
    return total,todo


def caps():
    def cost(p):
        a,b,c,d = p
        pairs = max(a,b)+max(a,c)+max(b,d)+max(c,d)
        return max(a+d,b+c)+3*pairs+6*max(p)-5*sum(p)
    data = {(cost(p),sum(p)) for p in product(range(5),repeat=4)
            if min(p)==0 and sum(p)<=9}
    counts = {}
    for r in (20,22,23,24,25,27):
        row = []
        for z in range(4):
            weights = []
            for u,i in data:
                for v,j in data:
                    k,rem = divmod(r-u-v,6)
                    if not rem and k>=0 and (i+j-k)%4==z:
                        weights.append(3*(i+j)+k)
            row.append(min(weights))
        assert max(row)<=27
        counts[str(r)] = row
    return counts


def main():
    total,todo = uncovered()
    count = len(todo)
    data = json.loads(Path(__file__).with_name("witnesses.json").read_text())
    for n,m,points in data:
        cells = {tuple(p) for p in points}
        assert all(len(p)==3 and all(type(k) is int for k in p) for p in cells)
        assert (n,m) in todo and len(cells)==n and connected(cells)
        assert (0,0,0) in cells and all(max(col)>min(col) for col in zip(*cells))
        assert measure(sorted(cells))==6*n+m, (n,m)
        todo.remove((n,m))
    assert not todo
    return dict(cap_weights=caps(),upper_six_volume=top(74),pairs=total,
                tree_pairs=total-count,explicit_witnesses=count)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Python assertions required")
    print(json.dumps(main(),indent=2))
