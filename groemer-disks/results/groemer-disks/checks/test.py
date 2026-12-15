"""Independent checks using exact integer arithmetic. No Lean tables are read."""
from math import isqrt
import json
from pathlib import Path
from itertools import permutations

def exceptional(d):
    """Test divisibility by a positive power of 9 with residual 2 mod 3."""
    if not d or d % 9:
        return False
    while d % 9 == 0:
        d //= 9
    return d % 3 == 2

def steps(n):
    # ceil(sqrt(12 n - 3)) - 3
    u = 12*n - 3
    t = isqrt(u)
    t += t*t < u
    return t-3 + exceptional(t*t-u)

def verify_parameters(n,k,f):
    p,q,l,h = f
    assert 0 <= min(h,l) <= max(h,l) <= min(p,q)
    assert 2*(p+q)-(l+h) == k
    assert 2*(p+1)*(q+1)-l*(l+1)-h*(h+1) == 2*n
    assert (k+3)**2+3-12*n == (p+q-2*(l+h))**2+3*(p-q)**2+3*(l-h)**2

def recover(d,k,rep):
    a,b,c = rep
    for x in (a,-a):
        if (x+k)%3:
            continue
        for y,z in ((b,c),(c,b)):
            if (x-y)%2 or (k-z)%2:
                continue
            u,v=(2*k-x)//3,(k-2*x)//3
            return (u+y)//2,(u-y)//2,(v+z)//2,(v-z)//2
    raise ValueError((d,k,rep))

def check_range(limit=1_000_000):
    # Independent of the bit-packed certificate. Enumerate y,z first.
    yz = {3*(y*y+z*z):(y,z) for y in range(69) for z in range(y+1)}
    reps={}
    for t,(y,z) in yz.items():
        for x in range(isqrt(max(0,13999-t))+1):
            reps[x*x+t]=(x,y,z)
    small={}
    for p in range(1,16):
        for q in range(1,p+1):
            for h in range(q+1):
                for l in range(h+1):
                    n=(p+1)*(q+1)-(l*(l+1)+h*(h+1))//2
                    if 3<=n<=90 and 2*(p+q)-l-h==steps(n):
                        small[n]=(p,q,l,h)
    count,top,first=0,0,None
    assert steps(2)==2
    for n in range(3,limit+1):
        k=steps(n)
        assert k+2 < 2*n
        if k!=isqrt(12*n-4)-2:
            count+=1
            first=first or n
        d=(k+3)**2+3-12*n
        assert 0<=d<14000 and not exceptional(d)
        top=max(top,d)
        if n>=91:
            assert 7*d<=k*k
            f=recover(d,k,reps[d])
        else:
            f=small[n]
        verify_parameters(n,k,f)
    assert first==121
    return dict(from_n=2,to_n=limit,first_exception=first,exceptions=count,
                largest_discriminant=top,frames=limit-2)

def sub(q,p):
    return q[0]-p[0], q[1]-p[1]


def det(p,q):
    return p[0]*q[1]-p[1]*q[0]


def dot(p,q):
    # Half the Euclidean dot product for (x,y) mapped to (2x+y,sqrt(3)y).
    x,y = p
    u,v = q
    return (2*x+y)*u+(x+2*y)*v


def rim(S):
    edges=[]
    for p,q in permutations(S,2):
        v = sub(q,p)
        for r in S:
            u = sub(r,p)
            z = det(v,u)
            if z < 0 or (z == 0 and 0 < dot(v,u) < dot(v,v)):
                break
        else:
            edges.append((p,q))
    return edges


def witness():
    S = [tuple(p) for p in json.loads(Path(__file__).with_name("centers121.json").read_text())["axial_centers"]]
    assert S == [(i,j) for i in range(13) for j in range(14) if 10<=i+j<=22]
    assert len(S) == len(set(S)) == 121
    assert min(2*dot(sub(p,q),sub(p,q)) for p,q in permutations(S,2)) == 4
    w = rim(S)
    assert len(w)==steps(121)==37
    assert all(2*dot(sub(p,q),sub(p,q)) == 4 for p,q in w)
    assert sum(det(p,q) for p,q in w)==203
    return dict(n=len(S),rim=len(w),perimeter=2*len(w),area_sqrt3=203)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization flags")
    assert len(rim([(0,0),(1,0),(2,0),(3,0)])) == 6
    assert len(rim([(0,0),(1,0),(2,0),(0,1)])) == 4
    assert len(rim([(0,0),(1,0),(0,1)])) == 3
    print(json.dumps(dict(range_check=check_range(),candidate=witness()),indent=2))
