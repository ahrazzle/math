"""Exact finite core expansion for perfect polycubes. Standard library only."""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product, groupby
from math import comb
from fractions import Fraction

# Each edge (u,v,c) goes in the positive direction of color c. New colors
# introduced by the recursion have a prescribed order of the components.


def coordinates(edges,d):
    adj = [[] for _ in range(len(edges)+1)]
    for u,v,c in edges:
        adj[u].append((v,c,1))
        adj[v].append((u,c,-1))
    points = [None]*len(adj)
    points[0] = (0,)*d
    todo = [0]
    while todo:
        u = todo.pop()
        for v,c,s in adj[u]:
            if points[v] is None:
                x = list(points[u])
                x[c] += s
                points[v] = tuple(x)
                todo.append(v)
    assert None not in points and len(set(points))==len(adj)
    return tuple(tuple(x-min(col) for x in col) for col in zip(*points))


def presentations(edges,d):
    # A histogram fixes the sign unless symmetric and fixes the order
    # of the axes up to permuting equal keys.
    cols = coordinates(edges,d)
    bins = []
    for j,c in enumerate(cols):
        m = max(c)
        a = tuple(c.count(x) for x in range(m+1))
        b = a[::-1]
        bins.append((min(a,b),j,tuple(s for s,h in [(1,a),(-1,b)] if h<=h[::-1])))
    bins.sort()
    groups = [tuple(block) for key,block in groupby(bins,key=lambda t:t[0])]
    for rows in product(*(permutations(g) for g in groups)):
        flat = sum(rows,())
        p = tuple(j for key,j,choices in flat)
        for signs in product(*(choices for key,j,choices in flat)):
            axes = [cols[j] if s>0 else tuple(max(cols[j])-t for t in cols[j])
                    for j,s in zip(p,signs)]
            yield (tuple(sorted(zip(*axes))),p,signs)


def key(edges,d):
    return min(k for k,p,s in presentations(edges,d))


def parts(n):
    if n==0:
        yield ()
    for i in range(1,n+1):
        for a in parts(n-i):
            yield (i,)+a


def choose(edges):
    # A marked vertex may be new, in the interior of a core edge.
    size = len(edges)+1
    for i in range(size):
        yield edges,i
    for t,(a,b,c) in enumerate(edges):
        yield edges[:t]+((a,size,c),(size,b,c))+edges[t+1:],size


def marked(edges,left,right):
    for h,u in choose(edges) if left else [(edges,None)]:
        for k,v in choose(h) if right else [(h,None)]:
            yield k,u,v


def join(blocks,dims):
    n = 0
    offset = 0
    extra = sum(dims)
    edges = []
    for j,((rows,u,v),m) in enumerate(zip(blocks,dims)):
        if j:
            edges.append((last,n+u,extra))
        if v is not None:
            last = v+n
        edges.extend((a+n,b+n,c+offset) for a,b,c in rows)
        offset += m
        n += len(rows)+1
    return tuple(edges)


@lru_cache(None)
def cores(d):
    if d==0:
        return ((),)
    if d==1:
        return (((0,1,0),),)
    seen = {}
    for dims in parts(d-1):
        for start,end in [(0,0),(0,1),(1,1)]:
            # Reversal allows omitting the singleton-only-at-start case.
            sizes = (0,)*start+dims+(0,)*end
            if len(sizes)<2:
                continue
            for blocks in product(*(cores(m) for m in sizes)):
                choices = [marked(edges,j>0,j+1<len(sizes))
                           for j,edges in enumerate(blocks)]
                for z in product(*choices):
                    h = join(z,sizes)
                    assert len(h)<=4*d-3
                    seen.setdefault(key(h,d),h)
    return tuple(seen.values())


def symmetries(edges,d):
    P = list(presentations(edges,d))
    k,r,s = P[0]
    order = tuple(r.index(i) for i in range(d))
    for K,t,u in P:
        if K!=k:
            continue
        p = tuple(t[i] for i in order)
        signs = tuple(u[i]*s[i] for i in order)
        neg = sum(a>b for j,a in enumerate(p) for b in p[j+1:])+signs.count(-1)
        yield p,signs,(-1)**neg


def signature(edges,p,signs):
    widths = Counter(e[2] for e in edges)
    seen = set()
    cycles = []
    for i in range(len(p)):
        if i in seen:
            continue
        j,k,s = i,0,1
        while j not in seen:
            assert widths[i]==widths[j]
            seen.add(j)
            k += 1
            s *= signs[j]
            j = p[j]
        assert j==i
        cycles.append((k,widths[i],s))
    return tuple(sorted(cycles))


@lru_cache(None)
def inventory(d):
    # Coefficients for all symmetries and for orientation-preserving ones.
    table = Counter()
    for edges in cores(d):
        group = list(symmetries(edges,d))
        for p,s,det in group:
            table[signature(edges,p,s),det] += Fraction(1,len(group))
    return table


def compositions(t,b,s):
    if t<b:
        return 0
    if s==1:
        return comb(t-1,b-1)
    if b%2:
        return comb((t-1)//2,b//2)
    return 0 if t%2 else comb(t//2-1,b//2-1)


def evaluate(table,d,n):
    """Return counts modulo all lattice isometries and modulo proper ones."""
    assert d>=1 and n>=d+1
    q,r = divmod(n-1,d)
    free = proper = Fraction(0)
    for (cycles,det),a in table.items():
        coeff = [1]+[0]*r
        for k,b,s in cycles:
            lo,hi = compositions(q,b,s),compositions(q+1,b,s)
            coeff = [x*lo+(coeff[j-k]*hi if j>=k else 0)
                     for j,x in enumerate(coeff)]
        free += a*coeff[r]
        proper += a*(1+det)*coeff[r]
    assert free.denominator==proper.denominator==1
    return int(free),int(proper)


def count(d,n):
    assert d>=1 and n>=1
    if n<=d:
        # Unlabelled trees with n vertices. A spare axis removes chirality.
        a = unlabelled(n)
        return (a,a)
    return evaluate(inventory(d),d,n)


def unlabelled(n):
    # Otter's rooted-tree recurrence and U(x)=T(x)-(T(x)^2-T(x^2))/2.
    t = [0,1]
    for i in range(2,n+1):
        m = sum(t[i-j]*sum(h*t[h] for h in range(1,j+1) if j%h==0)
                for j in range(1,i))
        assert m%(i-1)==0
        t.append(m//(i-1))
    return t[n]-(sum(t[i]*t[n-i] for i in range(1,n))-(t[n//2] if n%2==0 else 0))//2

