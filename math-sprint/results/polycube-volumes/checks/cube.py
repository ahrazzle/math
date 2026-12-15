"""Exact, direct 3D hull check in the full 3×3×3 box, with a defect filter."""
from itertools import combinations, permutations, product
from math import gcd
from collections import Counter
import json
from slabs import hull, area2, composite, three

cells = list(product(range(3), repeat=3))
vertices = list(product(range(4), repeat=3))
verts = [sum(1 << vertices.index(tuple(a+b for a,b in zip(p,u)))
         for u in product(range(2), repeat=3)) for p in cells]


def primitive(a,b,c):
    x,y,z = (u-v for u,v in zip(b,a))
    r,s,t = (u-v for u,v in zip(c,a))
    n = (y*t-z*s,z*r-x*t,x*s-y*r)
    g = gcd(*n)
    return tuple(x//g for x in n) if g else None


def planes():
    # A supporting plane of a 3D lattice polytope contains three
    # noncollinear lattice vertices. Include both orientations.
    hp = set()
    for a,b,c in combinations(vertices,3):
        n = primitive(a,b,c)
        if n:
            d = sum(x*y for x,y in zip(n,a))
            hp.add((n,d))
            hp.add((tuple(-t for t in n),-d))
    result = []
    for n,d in sorted(hp):
        values = [sum(x*y for x,y in zip(n,v)) for v in vertices]
        on = sum(1<<j for j,t in enumerate(values) if t==d)
        above = sum(1<<j for j,t in enumerate(values) if t>d)
        axis = next(i for i,x in enumerate(n) if x)
        result.append((on,above,d,axis,abs(n[axis])))
    return result


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def volume6(mask,table):
    v = 0
    for i in bits(mask):
        v |= verts[i]
    total = 0
    for on,above,d,axis,denom in table:
        if v&above or d==0:
            continue
        face = v&on
        if not face or not face&(face-1):
            continue
        pts = [vertices[i][:axis]+vertices[i][axis+1:] for i in bits(face)]
        if len(pts)<3:
            continue
        area = area2(hull(pts))
        # Signed pyramid over an oriented face, using the origin as apex.
        assert (d*area)%denom==0
        total += d*area//denom
    return total


def transforms():
    for perm in permutations(range(3)):
        for flip in product(range(2),repeat=3):
            yield [1<<cells.index(tuple(2-p[j] if f else p[j]
                         for j,f in zip(perm,flip))) for p in cells]


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    table = planes()
    assert volume6(1,table)==6 and volume6((1<<27)-1,table)==162
    adj = [sum(1<<j for j,q in enumerate(cells) if
               sum(abs(a-b) for a,b in zip(p,q))==1) for p in cells]
    def connected(mask):
        front = mask & -mask
        seen = front
        while front:
            i = (front & -front).bit_length()-1
            new = adj[i] & mask & ~seen
            seen |= new
            front = (front ^ (1<<i)) | new
        return seen==mask
    planar = list(product(range(3),repeat=2))
    groups = [[] for _ in range(4)]
    defect = [99]*512
    for m in range(1,512):
        poly = hull((x+i,y+j) for k in bits(m) for x,y in [planar[k]]
                    for i,j in product(range(2),repeat=2))
        defect[m] = area2(poly)-2*bin(m).count('1')
        if defect[m]<=3:
            groups[defect[m]].append(m)
    def slices(axis):
        return [[sum(((m>>i)&1) << (3*axis_index+j) for i,p in enumerate(planar)
                  for j in [p[1-axis]] if p[axis]==v) for m in range(512)]
                for v in range(3) for axis_index in range(3)]
    x,y = slices(0),slices(1)
    def eligible(tab,a,b,c):
        return sum(defect[tab[j][a] | tab[j+1][b] | tab[j+2][c]]
                   for j in (0,3,6)) <= 3
    sym = list(transforms())
    covered = set()
    tally = Counter()
    hits = Counter()
    for da,db,dc in product(range(4),repeat=3):
        if da+db+dc>3:
            continue
        for a,b,c in product(groups[da],groups[db],groups[dc]):
            tally['profiles'] += 1
            if not a&b or not b&c or not eligible(x,a,b,c) or not eligible(y,a,b,c):
                continue
            mask = a | (b<<9) | (c<<18)
            if mask in covered or not connected(mask):
                continue
            idx = list(bits(mask))
            n = len(idx)
            if n<5:
                continue
            orbit = {sum(row[i] for i in idx) for row in sym}
            covered.update(orbit)
            tally['orbits'] += 1
            m = volume6(mask,table)-6*n
            assert m>=0
            if m==10:
                assert n==25
            if m==11 and n>=7:
                assert three(n+2) or (n%2 and composite((n+3)//2)) or n%6==2
            if m==13 and n>=7:
                assert n%4==0 or n%6==1
            if m in (10,11,13):
                hits[(m,n)] += len(orbit)
    tally['labelled'] = len(covered)
    print(json.dumps({**tally,'hits':[dict(m=m,n=n,count=v) for
                             (m,n),v in sorted(hits.items())]},indent=2))


if __name__ == '__main__':
    main()
