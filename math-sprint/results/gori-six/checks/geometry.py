"""Generate all tree/sphere pairs, then obtain ternary upper bounds.
No floating point arithmetic, external data or third-party libraries.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product

COORD = tuple(range(6))
VERT = tuple(range(7))
TRI = tuple(combinations(COORD,3))
QUAD = tuple(combinations(VERT,4))


def parity(p):
    return (-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:])


def root_code(adj, i, parent=-1):
    return tuple(sorted(root_code(adj,j,i) for j in adj[i] if j!=parent))


def trees():
    """Add a leaf at each possible vertex, up to isomorphism."""
    old = [((),)]
    for n in range(1,7):
        new = {}
        for adj in old:
            for i in range(n):
                graph = adj[:i]+(adj[i]+(n,),)+adj[i+1:]+((i,),)
                new[min(root_code(graph,j) for j in range(n+1))] = graph
        old = list(new.values())
    for graph in old:
        paths = [None]*7
        paths[0] = (0,)*6
        stack = [0]
        edge = 0
        while stack:
            i = stack.pop()
            for j in graph[i]:
                if paths[j] is None:
                    p = list(paths[i])
                    p[edge] = 1
                    edge += 1
                    paths[j] = tuple(p)
                    stack.append(j)
        assert edge==6 and None not in paths
        yield paths


def spheres():
    """All triangulated boundaries on all subsets, modulo orientation."""
    tetra = tuple(combinations(range(4),3))
    old = {tetra}
    for n in range(4,8):
        result = set()
        for faces in old:
            for perm in permutations(VERT,n):
                result.add(tuple(sorted(tuple(sorted(perm[i] for i in f)) for f in faces)))
        yield from sorted(result)
        if n==7:
            return
        new = set()
        for faces in old:
            for f in faces:
                extra = [(i,j,n) for i,j in combinations(f,2)]
                new.add(tuple(sorted((set(faces)-{f}) | set(extra))))
            for e in combinations(range(n),2):
                pair = [f for f in faces if set(e)<=set(f)]
                if not pair:
                    continue
                assert len(pair)==2
                extra = [tuple(sorted((x,y,n))) for f in pair for x in e for y in set(f)-set(e)]
                new.add(tuple(sorted((set(faces)-set(pair)) | set(extra))))
        # One representative per isomorphism class suffices at the next step.
        old = []
        while new:
            sample = min(new)
            old.append(sample)
            for p in permutations(range(n+1)):
                image = tuple(sorted(tuple(sorted(p[i] for i in f)) for f in sample))
                new.discard(image)
                if not new:
                    break


def orient(faces):
    signs = {faces[0]:1}
    while len(signs)<len(faces):
        before = len(signs)
        for f in faces:
            for g,v in list(signs.items()):
                if len(set(f)&set(g))==2:
                    a, = set(f)-set(g)
                    b, = set(g)-set(f)
                    s = -v*(-1)**(f.index(a)+g.index(b))
                    assert signs.setdefault(f,s)==s
        assert len(signs)>before
    return tuple(sorted(signs.items()))


def relations():
    """The rank-four three-term relations with two fixed indices."""
    for i,j in combinations(VERT,2):
        for a,b,c,d in combinations([k for k in VERT if k not in (i,j)],4):
            row = []
            for x,y,z,w in ((a,b,c,d),(a,c,d,b),(a,d,b,c)):
                p,q = (i,j,x,y),(i,j,z,w)
                row.append((QUAD.index(tuple(sorted(p))), QUAD.index(tuple(sorted(q))),
                            parity(p)*parity(q)))
            yield row


RELATIONS = tuple(relations())


@lru_cache(None)
def extensions(surface):
    sign = [0]*35
    for face,v in surface:
        for p in VERT:
            if p in face:
                continue
            q = (p,)+face
            i = QUAD.index(tuple(sorted(q)))
            s = parity(q)*v
            assert sign[i] in (0,s)
            sign[i] = s
    missing = [i for i,v in enumerate(sign) if not v]
    result = []
    for trial in product((-1,1),repeat=len(missing)):
        for i,v in zip(missing,trial):
            sign[i] = v
        if all(abs(sum(sign[i]*sign[j]*v for i,j,v in row))==1 for row in RELATIONS):
            result.append(tuple(sign))
    assert result
    return result


def minors(x,y,z):
    return tuple(x[i]*(y[j]*z[k]-y[k]*z[j])+x[j]*(y[k]*z[i]-y[i]*z[k])
                 +x[k]*(y[i]*z[j]-y[j]*z[i]) for i,j,k in TRI)


def volumes(points):
    faces = {f:minors(*(points[i] for i in f)) for f in combinations(VERT,3)}
    tets = []
    for q in QUAD:
        p = points[q[0]]
        sides = [tuple(a-b for a,b in zip(points[i],p)) for i in q[1:]]
        tets.append(minors(*sides))
    return faces,tets


def remedy(C,tets,signs):
    best = None
    for coords,v in zip(tets,signs):
        r = tuple(x+v*y for x,y in zip(C,coords))
        if all(-1<=x<=1 for x in r):
            key = (sum(abs(x) for x in r),r)
            if best is None or key<best:
                best = key
    assert best is not None
    return best[1]


# Coordinate symmetries of alternating three-forms.
def actions():
    for p in permutations(COORD):
        row = []
        for t in TRI:
            u = tuple(p[i] for i in t)
            row.append((TRI.index(tuple(sorted(u))),parity(u)))
        yield row


PERMS = tuple(actions())
FLIPS = tuple(tuple(x*y*z for x,y,z in ((s[i],s[j],s[k]) for i,j,k in TRI))
              for s in product((-1,1),repeat=6))


def representative(v,cache):
    """The cache holds only images under explicit signed permutations."""
    if v in cache:
        return cache[v]
    support = tuple(i for i,x in enumerate(v) if x)
    if support not in SUPPORTS:
        def permute(p):
            return tuple(sorted(p[i][0] for i in support))
        target = min(map(permute,PERMS))
        stabilizers = []
        for p in PERMS:
            image = tuple(sorted(p[i][0] for i in target))
            reverse = tuple((p[i][0],i,p[i][1]) for i in target)
            SUPPORTS[image] = (target,reverse,stabilizers)
            if image==target:
                stabilizers.append(p)
    target,reverse,choices = SUPPORTS[support]
    values = [0]*20
    for i,j,eps in reverse:
        values[j] = v[i]*eps
    known = REDUCED.setdefault(target,{})
    best = None
    for p in choices:
        a = [0]*20
        for t in target:
            j,eps = p[t]
            a[j] = values[t]*eps
        a = tuple(a)
        if a not in known:
            images = [tuple(x*y for x,y in zip(a,s)) for s in FLIPS]
            normal = min(images)
            for image in images:
                known[image] = normal
        h = known[a]
        if best is None or h<best:
            best = h
    cache[v] = best
    return best


SUPPORTS = {}
REDUCED = {}


def enumerate_cases():
    stats = Counter()
    surfaces = [orient(f) for f in spheres()]
    for f in surfaces:
        stats["boundaries_"+str(len(f)//2+2)] += 1
    cases = set()
    for points in trees():
        stats["trees"] += 1
        faces,tets = volumes(points)
        for surface in surfaces:
            stats["pairs"] += 1
            V = tuple(sum(row) for row in zip(*(
                (tuple(v*x for x in faces[f]) if v<0 else faces[f]) for f,v in surface)))
            if max(map(abs,V))<=1:
                cases.add(V)
            else:
                stats["nonternary"] += 1
                for signs in extensions(surface):
                    stats["sign_extensions"] += 1
                    cases.add(remedy(V,tets,signs))
    cache = {}
    reduced = {representative(v,cache) for v in sorted(cases)}
    stats["symmetry_classes"] = len(reduced)
    return sorted(reduced), dict(sorted(stats.items()))


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    print(enumerate_cases()[1])
