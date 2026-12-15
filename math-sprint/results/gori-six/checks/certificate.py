"""Exact polynomial certificates for the list of alternating three-forms."""
from collections import Counter
from itertools import combinations, permutations
import hashlib
import json

from geometry import COORD, TRI, enumerate_cases, parity

# A monomial has six exponent digits in base 8. No product below has
# individual exponent greater than four. Multiplication adds codes.
X = [8**i for i in COORD]
T = sum(X)
TRIPLES = [X[i]+X[j]+X[k] for i,j,k in TRI]
E = {t:1 for t in TRIPLES}
U = Counter(T+X[i]-X[j] for i in COORD for j in COORD)


def terms():
    """Nonzero terms for twice the matrix of the wedge product."""
    for i in COORD:
        for j in COORD:
            for p,q in combinations([k for k in COORD if k not in (i,j)],2):
                r = tuple(k for k in COORD if k not in (i,p,q))
                u = (j,p,q)
                sign = parity((i,p,q)+r)*parity(u)
                yield i,j,TRI.index(tuple(sorted(u))),TRI.index(r),sign


TERMS = tuple(terms())


def pairings(items):
    if not items:
        yield ()
        return
    for j in range(1,len(items)):
        for rest in pairings(items[1:j]+items[j+1:]):
            yield ((items[0],items[j]),)+rest


def pfaffian_terms():
    for matching in pairings(COORD):
        for bits in range(8):
            pairs = tuple(pair[::-1] if bits>>j&1 else pair
                          for j,pair in enumerate(matching))
            sign = parity(sum(pairs,()))
            yield T+sum(X[j] for i,j in pairs),sign,pairs


PF = tuple(pfaffian_terms())
assert len(PF)==120


def multiply(A,B):
    r = {}
    for k,x in A.items():
        if x:
            for j,y in B.items():
                if y:
                    r[k+j] = r.get(k+j,0)+x*y
    return r


def linear(a,A,b,B):
    C = {k:a*x for k,x in A.items()}
    for k,x in B.items():
        C[k] = C.get(k,0)+b*x
    return C


def polynomials(v):
    """Return 4B and 4L, replacing the positive part by a polynomial upper bound."""
    assert len(v)==20 and all(t in (-1,0,1) for t in v)
    D = {t:1 for t,c in zip(TRIPLES,v) if not c}
    Q = [[0]*6 for _ in COORD]
    for i,j,k,h,sign in TERMS:
        Q[i][j] += sign*v[k]*v[h]
    square = [[sum(Q[i][k]*Q[k][j] for k in COORD) for j in COORD] for i in COORD]
    kappa = square[0][0]
    assert all(square[i][j]==kappa*(i==j) for i in COORD for j in COORD)
    B = Counter()
    for i in COORD:
        for j in COORD:
            B[T+X[j]-X[i]] += Q[i][j]**2-4
    B[T] -= 2*kappa
    B = linear(1,B,4,multiply(D,E))
    p = Counter()
    for exp,sign,matching in PF:
        c = sign
        for i,j in matching:
            c *= Q[i][j]
        p[exp] += c
    L = linear(4,multiply(D,U),1,{t:c for t,c in p.items() if c>0})
    return B,L


def nonnegative(poly):
    """Consume matching monomials by x^i + x^j >= 2 x^k with i+j = 2k."""
    negatives = sorted(k for k,v in poly.items() if v<0)
    if not negatives:
        return 0
    credit = {k:v for k,v in poly.items() if v>0}
    for k in negatives:
        need = -poly[k]
        candidates = []
        for i,u in credit.items():
            j = 2*k-i
            if j<=i or not u or not credit.get(j):
                continue
            # Check digits separately to exclude carries and borrows.
            if all(i//d%8+j//d%8==2*(k//d%8) for d in X):
                candidates.append((min(u,credit[j]),i,j))
        for _,i,j in sorted(candidates,reverse=True):
            take = min(credit[i],credit[j],(need+1)//2)
            credit[i] -= take
            credit[j] -= take
            need -= 2*take
            if need<=0:
                break
        assert need<=0, ("uncertified coefficient",k,need)
    return len(negatives)


def certify(v):
    B,L = polynomials(v)
    nb = nonnegative(B)
    EB = multiply(E,B)
    fast = linear(9,EB,-10,L)
    if all(t>=0 for t in fast.values()):
        return "direct",nb,0
    diff = linear(1,EB,-1,L)
    R = linear(9,multiply(E,diff),-10,multiply(U,B))
    nr = nonnegative(R)
    return "refined",nb,nr


def run():
    cases,stats = enumerate_cases()
    hist = Counter()
    checksum = hashlib.sha256()
    for v in cases:
        try:
            kind,nb,nr = certify(v)
        except AssertionError:
            print("Failed on",v)
            raise
        hist[kind] += 1
        hist["negative_B_terms"] += nb
        hist["negative_R_terms"] += nr
        checksum.update(bytes(t+1 for t in v))
    return dict(geometry=stats,polynomials=dict(sorted(hist.items())),sha256=checksum.hexdigest())


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    print(json.dumps(run(),indent=2))
