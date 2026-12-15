"""Second counting formula, modulo translations only, and leading terms."""
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, perm, prod
from fractions import Fraction


def partitions(items):
    if not items:
        yield ()
        return
    a,*xs = items
    for t in partitions(xs):
        yield ((a,),)+t
        for i,b in enumerate(t):
            yield t[:i]+((a,)+b,)+t[i+1:]


@lru_cache(None)
def trees(s,p,j):
    """Bipartite incidence trees. First p right nodes carry components.
    Further j right nodes are labelled junctions.
    """
    h = p+j
    edges = tuple((i,k) for i in range(s) for k in range(h))
    out = []
    for chosen in combinations(edges,s+h-1):
        # Union-find using a flat list of current component ids.
        parent = list(range(s+h))
        degree = [0]*h
        left = [[] for _ in range(s)]
        for i,k in chosen:
            x,y = parent[i],parent[s+k]
            if x==y:
                break
            parent = [x if v==y else v for v in parent]
            left[i].append(k)
            degree[k] += 1
        else:
            if min(degree[p:],default=2)>=2:
                out.append(tuple(map(tuple,left)))
    return tuple(out)


def slots(a,weights):
    """Inject distinguished components into the a+1 ordered positions."""
    r = len(weights)
    total = 0
    for u in range(min(2,r)+1):
        for H in combinations(range(r),u):
            total += perm(2,u)*perm(a-1,r-u)*prod(
                n if i in H else n*n for i,n in enumerate(weights))
    return total


@lru_cache(None)
def fixed(widths):
    if len(widths)==1:
        return 1
    d = len(widths)
    total = Fraction()
    for s in range(1,d+1):
        for S in combinations(range(d),s):
            rest = [i for i in range(d) if i not in S]
            for blocks in partitions(rest):
                B = [tuple(sorted(widths[i] for i in b)) for b in blocks]
                factor = (-1)**(s-1)*prod(fixed(w) for w in B)
                for j in range(s):
                    weights = [1+sum(w) for w in B]+[1]*j
                    for T in trees(s,len(B),j):
                        term = prod(slots(widths[i],[weights[k] for k in N])
                                    for i,N in zip(S,T))
                        total += Fraction(factor*term,factorial(j))
    assert total.denominator==1
    return int(total)


@lru_cache(None)
def block_counts(n,m=1):
    """Multiplicities of partitions of an n-set by ordered block sizes."""
    if not n:
        return (((),1),)
    out = []
    for b in range(m,n+1):
        for sizes,_ in block_counts(n-b,b):
            t = (b,)+sizes
            mult = factorial(n)//prod(factorial(v) for v in t)
            mult //= prod(factorial(t.count(v)) for v in set(t))
            out.append((t,mult))
    return tuple(out)


@lru_cache(None)
def leading(d):
    if d==1:
        return 1
    return sum((-1)**(s-1)*comb(d,s)*mult*s**(len(t)-1)*
               sum(v*v for v in t)**(s-1)*prod(v*v*leading(v) for v in t)
               for s in range(1,d) for t,mult in block_counts(d-s))

