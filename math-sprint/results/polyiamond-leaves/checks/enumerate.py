"""Exact tests for leaf counts and the apex inequality on spanning trees."""
from collections import Counter
from itertools import combinations
import json


def area(points):
    p = sorted(set(points))

    def half(seq):
        out = []
        for x,y in seq:
            while len(out)>1:
                a,b = out[-2]
                c,d = out[-1]
                if (c-a)*(y-b)>(d-b)*(x-a):
                    break
                out.pop()
            out.append((x,y))
        return out[:-1]

    cycle = half(p)+half(reversed(p))
    return sum(x*v-y*u for (x,y),(u,v) in zip(cycle,cycle[1:]+cycle[:1]))

def adjacent(cell):
    x,y,d = cell
    for a,b in [(0,1),(1,0),(0,0)]:
        yield x+(2*d-1)*a,y+(2*d-1)*b,1-d


def vertices(cell):
    x,y,d = cell
    for a,b in [(0,1),(1,0),(d,d)]:
        yield x+a,y+b





def normalize(G):
    a = min(x for x,y,d in G)
    b = min(y for x,y,d in G)
    return tuple(sorted(((x-a,y-b,d),mask) for (x,y,d),mask in G.items()))


def figures(pairs):
    new = set()
    for pair in pairs:
        G = dict(pair)
        for p in G:
            for k,q in enumerate(adjacent(p)):
                if q not in G:
                    H = G.copy()
                    H[q] = 1 << k
                    H[p] |= 1 << k
                    new.add(normalize(H))
    return new


def measure(G):
    n = len(G)
    i = sum(1-2*p[2] for p in G)
    a,b,c = [sum((mask>>j)&1 for mask in G.values())//2 for j in range(3)]
    assert a+b+c == n-1
    t = (n-1)**2-1+i*i
    assert t%4==0
    psi = n+a*b+b*c+c*a-t//4
    V = {z for x in G for z in vertices(x)}
    A = area(V)
    U = (max(y for x,y in V),max(x for x,y in V),max(-x-y for x,y in V))
    D = (max(-y for x,y in V),max(-x for x,y in V),max(x+y for x,y in V))
    return psi-A,A,(U,D)


def examine(G,totals):
    gap,A,_ = measure(G)
    leaves = {p:(p[2],m.bit_length()-1) for p,m in G.items() if m in (1,2,4)}
    assert gap>=max(0,len(leaves)-6)
    totals['pairs'] += 1
    totals['extra_contacts'] += sum(q in G for p in G for q in adjacent(p))>2*len(G)-2
    totals['over_six'] += len(leaves)>6
    totals['tight_over_six'] += len(leaves)>6 and gap==len(leaves)-6
    types = Counter(leaves.values())
    for p,(c,k) in leaves.items():
        q = list(adjacent(p))[k]
        H = G.copy()
        del H[p]
        H[q] ^= 1 << k
        new,B,sup = measure(H)
        mu = sum(sup[1-c])-sup[c][k]-sup[1-c][k]
        slack = mu-(A-B)
        assert slack>=0
        m = types[c,k]
        totals['leaves'] += 1
        if m<=2:
            assert gap>=slack
            totals['covered'] += 1
        elif slack>gap:
            totals['unrestricted_failures'] += 1
        if m==2:
            base = max((y,x,-x-y)[k]*(1-2*c) for r in H
                       if r[2]!=c for x,y in vertices(r))
            if sup[c][k]==base:
                assert new>=1
                totals['singleton_savings'] += 1
        if gap==0:
            assert slack==0
            totals['sharp'] += 1
            if G[q]==7 and all(r==p or G[r] not in (1,2,4) for r in adjacent(q)):
                totals['lonely_sharp'] += 1


def many_leaves():
    # Deleting all leaves at once leaves a connected core. Reattach at free sides.
    out = Counter()
    sizes = Counter()
    pairs = {(((0,0,d),0),) for d in (0,1)}
    for j in range(2,8):
        pairs = figures(pairs)
        if j<5:
            continue
        for pair in pairs:
            G = dict(pair)
            options = [(p,k,q) for p in G for k,q in enumerate(adjacent(p)) if q not in G]
            for v in range(7,15-j):
                for leaves in combinations(options,v):
                    if len({q for p,k,q in leaves}) != v:
                        continue
                    H = G.copy()
                    for p,k,q in leaves:
                        H[p] |= 1 << k
                        H[q] = 1 << k
                    if any(H[p] in (1,2,4) for p in G):
                        continue
                    examine(H,out)
                    sizes[(v+j,v)] += 1
    assert out["pairs"]==out["over_six"]>0
    return dict(sizes=[[n,v,sizes[n,v]] for n,v in sorted(sizes)],totals=dict(sorted(out.items())))


def witness():
    cells = {(0,0,1),(0,1,0),(0,1,1),(0,2,0),(0,2,1),(1,0,0),(1,1,0),(1,2,0)}
    G = {p:sum(1<<k for k,q in enumerate(adjacent(p)) if q in cells) for p in cells}
    gap,A,_ = measure(G)
    p = (1,1,0)
    k = G[p].bit_length()-1
    m = sum(r[2]==0 and G[r]==G[p] for r in G)
    del G[p]
    G[list(adjacent(p))[k]] ^= 1<<k
    _,B,sup = measure(G)
    slack = sum(sup[1])-sup[0][k]-sup[1][k]-A+B
    assert (m,gap,slack)==(3,1,2)
    return dict(m=m,gap=gap,slack=slack)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Enable assertions")
    tests = Counter()
    pairs = {(((0,0,d),0),) for d in (0,1)}
    rows = []
    for n in range(2,11):
        pairs = figures(pairs)
        for pair in pairs:
            examine(dict(pair),tests)
        rows.append([n,len(pairs)])
    print(json.dumps(dict(by_size=rows,totals=dict(sorted(tests.items())),kurz=witness(),many=many_leaves()),indent=2))

