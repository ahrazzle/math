"""Integer checks of candidates, floating-point stress tests of the proof estimates."""
import json, sys
from collections import Counter
from pathlib import Path
from random import Random
from math import pi, sqrt, cos, sin, atan2, hypot
from itertools import combinations, combinations_with_replacement
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from minimum import bound, witness, centers

tau = pi/3
s = sqrt(3)
alpha = 2-s
beta = 6*alpha/pi
cap = 2-beta
out = Counter()


def constructions():
    table = {}
    for a in range(53):
        for x,y,z in combinations_with_replacement(range(a+1),3):
            if y+z>a:
                continue
            n = ((a+2)*(a+1)-x*(x+1)-y*(y+1)-z*(z+1))//2
            table[n] = min(table.get(n,10**9),3*a-x-y-z)
            out['cut_multisets'] += 1
    exc = []
    for n in range(1,20001):
        v = bound(n)
        if v['exceptional']:
            exc.append(n)
        p = v['steps']
        cuts = witness(n,p)
        out["witnesses"] += 1
        if p<=78:
            # s <= 2p/3, by adding the three pairwise cut constraints.
            assert table[n]==p
            pts = set(centers(cuts))
            assert len(pts)==n
            edges = sum((i+u,j+w) in pts for i,j in pts for u,w in [(1,0),(0,1),(1,-1)])
            assert edges == 3*n-3-p
            out["exact_minima_among_cuts"] += 1
    assert exc[0]==121
    out["exceptions"] = len(exc)
    out["first_exceptions"] = exc[:8]
    out["first_case"] = {**bound(121),"cuts":witness(121,37)}


def density_margins():
    # Directed rational bounds, with the usual 3.14 < pi < 22/7.
    from fractions import Fraction as F
    lo,hi = F('3.14'),F(22,7)
    l,u = F('1.73205'),F('1.7321')
    assert l*l<3<u*u and F('1.414')**2<2
    assert (6-l)/4 < F('1.068') and F('1.5')*(2-l)<F('.402')
    assert (2-F('1.068')*(4-2*F('1.414')))*2/hi > F('.4')
    assert F('.402') < F('.4')*lo/3
    assert F('.77')*lo/3>3*(2-l)
    assert F('.65')*lo/3>F('2.5')*(2-l)
    assert F('.51')<6*(2-u)/hi<6*(2-l)/lo<F('.52')
    assert (u+F('.19'))**2 < 4-F('.52')**2
    x=151*lo/720
    assert (4*(x-x**3/6))**2 > 4*F('1.49')
    assert 2*(1-(hi/12)**2/2)-u>F('.19')>F('.65')*F('15.5')*hi/180
    for t,c in [(1/u,F('.25')),(1/u+F(2,15),F('.40'))]:
        assert 4*t*(1+t*t)/hi**2>c
    for v,c in [(F('.2'),F('.25')),(F(19,51),F('.40'))]:
        assert F('.19')-F('.325')*v-F('.65')**2/(16*c)>0
    assert F('.19')>F('.26')*hi/6+F('.26')**2/4
    assert 3/hi>F('.65')
    # A discrete test of the sharper recursion when r is nonzero.
    for b in range(3,91):
        for r in range(1,31):
            z=b+r
            if z>=7:
                assert 12*b+(z-7+3)**2+3<=(z+2)**2+3
                out["tight_peel_margins"]+=1
            assert (b+3)**2+(r+3)**2+6<=(b+r+5)**2+3


def rings():
    # Stress the combinatorial peel on nested convex cycles. Delaunay is
    # unnecessary for this step. Forward steps in each cycle are ordered
    # by the direction of their outward midpoint.
    for sizes,expected in [([5],1),([5,11,17,23,29,35,41],1),
                           ([6,12,16],2),([6,12,18,24,27],3)]:
        coords={0:(0.,0.)}
        faces=set()
        def face(a,b,c):
            assert cross(sub(coords[b],coords[a]),sub(coords[c],coords[a]))>0
            faces.add(tuple(sorted((a,b,c))))
        for level,n in enumerate(sizes,1):
            new=list(range(len(coords),len(coords)+n))
            for i,p in enumerate(new):
                coords[p]=(2.3*level*cos(2*pi*i/n),2.3*level*sin(2*pi*i/n))
            if level==1:
                for i in range(n):
                    face(0,new[i],new[(i+1)%n])
            else:
                i=j=0
                m=len(old)
                while i<m or j<n:
                    if (2*i+1)*n<=(2*j+1)*m:
                        face(old[i%m],new[j%n],old[(i+1)%m])
                        i+=1
                    else:
                        face(old[i%m],new[j%n],new[(j+1)%n])
                        j+=1
            old=new
        dev={}
        for t in faces:
            angles=[]
            for a,b in edges(t):
                c,=set(t)-{a,b}
                x,y=sub(coords[a],coords[c]), sub(coords[b],coords[c])
                angles.append(atan2(abs(cross(x,y)),dot(x,y)))
            dev[t]=max(abs(x-tau) for x in angles)
        es={e for t in faces for e in edges(t)}
        assert min(norm(sub(x,y)) for x,y in combinations(coords.values(),2))>=4
        r=peel(set(coords),es,faces,dev)
        assert r==expected and sizes[-1]+r==bound(len(coords))['L']
        out["nested_cycles"]+=1


def angles():
    for i in range(1,180):
        for j in range(1,180-i):
            t = [u*pi/180 for u in (i,j,180-i-j)]
            sn = [sin(x) for x in t]
            for f in (1,1.000001,1.21,5):
                q = sum(min(cap,(f*sin(x)/min(sn))**2)*cos(x)/sin(x) for x in t)
                assert q >= s+beta*max(abs(x-tau) for x in t)-1e-10
                assert q-s >= .65*(tau-min(t))-1e-10
                for x in t:
                    w = x-tau
                    if w>0:
                        assert q-s+min(.19,.65*w) >= .77*w-1e-10
                        out["positive_angles"]+=1
                out["angle_tests"] += 1
    for h in range(1,10001):
        v = h*pi/20000
        for a,b in ((2,2),(2,3.5),(3,8)):
            loss = a*b*sin(v)/2-2*a*b*(1-cos(v))/(a+b+sqrt(a*a+b*b+2*a*b*cos(v)))
            assert loss > beta*v
            rho1=(6-s)/4
            assert loss-(rho1-1)*(a*b*sin(v)/2-loss)>.4*v
            out["trim_tests"] += 1


def polygon():
    for k in (18,30,42,54,90):
        h = pi/k
        R = 1/cos(h)
        assert 1 < R < 1.016 and 0 < 2*R-s < .30
        def support(theta):
            return R*cos((theta+h)%(2*h)-h)
        for j in range(21):
            t = j*h/20
            # Direct support over all k vertices after a quarter-turn.
            real = R*max(cos(t+pi/2-(2*i+1)*h) for i in range(k))
            assert abs(real-support(t))<1e-12
            for i in range(1,91):
                v = i*pi/180
                for x,y in ((2,2),(2,2*R),(6,2)):
                    a,b = x*cos(t)+y*cos(t+v),x*sin(t)+y*sin(t+v)
                    loss = x*y*sin(v)/2+hypot(a,b)*support(atan2(b,a))
                    loss -= x*support(t)+y*support(t+v)
                    assert loss > .46*v
                    out["weighted_trims"] += 1
    assert 2*sqrt(cap) < 2.5 < 4*sin(13*pi/60)
    assert sqrt(4-beta**2)-s > .19
    assert 2*cos(pi/15)-s > .18


def sub(x,y):
    return x[0]-y[0],x[1]-y[1]


def dot(x,y):
    return x[0]*y[0]+x[1]*y[1]


def cross(x,y):
    return x[0]*y[1]-x[1]*y[0]


def norm(x):
    return dot(x,x)


def edges(t):
    return list(combinations(sorted(t),2))


def delaunay(pts):
    # All predicates here are exact. Skip nongeneric samples.
    tris = set()
    for a,b,c in combinations(pts,3):
        x,y = sub(b,a),sub(c,a)
        d = cross(x,y)
        if d==0:
            return None
        for p in pts:
            if p in (a,b,c):
                continue
            z = sub(p,a)
            val = d*(norm(x)*cross(y,z)+norm(y)*cross(z,x)+norm(z)*d)
            if val==0:
                return None
            if val<0:
                break
        else:
            tris.add((a,b,c))
    return tris


def peel(nodes,es,faces,dev,depth=0):
    out["peeling_nodes"] += 1
    out["max_depth"] = max(out["max_depth"],depth)
    n = len(nodes)
    b = 3*n-3-len(es)
    assert len(faces)==2*n-2-b
    freq = Counter(e for t in faces for e in edges(t))
    bd = {v for e in es if freq[e]<2 for v in e}
    if n==1:
        bd = set(nodes)
    inside = nodes-bd
    k = 6*len(inside)-sum(v in inside for e in es for v in e)
    angular = sum(dev[t] for t in faces if 0<len(inside.intersection(t))<3)
    assert abs(k)*tau <= angular + 1e-8
    r = max(k,0)
    out["positive_nodes"] += int(k>0)
    parts = []
    remain = set(inside)
    while remain:
        stack = [remain.pop()]
        part = set(stack)
        while stack:
            v = stack.pop()
            for e in es:
                if v in e:
                    for w in e:
                        if w in remain:
                            remain.remove(w)
                            part.add(w)
                            stack.append(w)
        parts.append(part)
        r += peel(part,{e for e in es if part.issuperset(e)},
                  {t for t in faces if part.issuperset(t)},dev,depth+1)
    out["split_nodes"] += int(len(parts)>1)
    if r>0 and 12*n>(b+r+2)**2+3:
        assert k>=0 and len(parts)==1 and len(bd)==b
        assert sum(bd.issuperset(e) for e in es)==b
        out["tight_positive_subtrees"]+=1
    assert 12*n <= (b+r+3)**2+3
    return r


def lattices():
    # Independently build triangulations, including long straight boundaries.
    for n in (3,4,7,121,163,211,235,265,292,325,355,469):
        p = bound(n)['steps']
        nodes = set(centers(witness(n,p)))
        es,faces = set(),set()
        for i,j in nodes:
            for u,v in ((1,0),(0,1),(1,-1)):
                w = (i+u,j+v)
                if w in nodes:
                    es.add(((i,j),w))
            a,b,c,d = (i,j),(i+1,j),(i,j+1),(i+1,j+1)
            for t in ((a,b,c),(a,(i-1,j),(i,j-1))):
                if nodes.issuperset(t):
                    faces.add(tuple(sorted(t)))
        assert 3*n-3-len(es)==p
        assert peel(nodes,es,faces,dict.fromkeys(faces,0))==0
        out["triangular_lattices"] += 1
    # Cocircular squares give the second equality type in the triangle lemma.
    for size in (2,3,4,5,11,16):
        nodes = {(i,j) for i in range(size) for j in range(size)}
        faces = set()
        for i in range(size-1):
            for j in range(size-1):
                a,b,c,d = (i,j),(i+1,j),(i,j+1),(i+1,j+1)
                pair = ((a,b,c),(b,c,d)) if (i+j)%2 else ((a,b,d),(a,c,d))
                faces.update(tuple(sorted(t)) for t in pair)
        es = {e for t in faces for e in edges(t)}
        r = peel(nodes,es,faces,dict.fromkeys(faces,pi/6))
        assert r<=len(faces)//2
        out["square_lattices"] += 1


def test(points):
    pts = sorted(points)
    faces = delaunay(pts)
    if faces is None:
        return False
    n = len(pts)
    es = {e for t in faces for e in edges(t)}
    assert min(norm(sub(a,b)) for a,b in combinations(pts,2))>=4
    freq = Counter(e for t in faces for e in edges(t))
    assert len(faces)==len(es)-n+1 and max(freq.values())<=2
    area,dev,obtuse = {},{},{}
    for t in sorted(faces):
        d = []
        for a,b in edges(t):
            c, = set(t)-{a,b}
            x,y = sub(a,c),sub(b,c)
            area[t] = abs(cross(x,y))/2
            ang = atan2(2*area[t],dot(x,y))
            d.append(abs(ang-tau))
            if dot(x,y)<=0:
                obtuse[t] = ((a,b),pi-ang)
        dev[t]=max(d)
    def perimeter():
        return sum((2-freq[e])*hypot(*sub(*e)) for e in es)
    initial = sum(area.values())+perimeter()
    rho = 0
    while True:
        for t,(e,v) in obtuse.items():
            if t in faces and freq[e]==1:
                rho += v
                faces.remove(t)
                es.remove(e)
                freq.subtract(edges(t))
                out["trimmed_faces"] += 1
                break
        else:
            break
    b = 3*n-3-len(es)
    r = peel(set(pts),es,faces,dev)
    d = sum(dev[t] for t in faces)
    assert d+1e-8 >= tau*r
    assert initial+1e-8 >= 2*s*(n-1)+alpha*b+perimeter()-2*b+beta*(d+rho)
    assert b+r>=bound(n)['L']
    assert initial+1e-8 >= 2*s*(n-1)+alpha*bound(n)['steps']
    out["packings"] += 1
    return True


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    constructions()
    density_margins()
    rings()
    angles()
    polygon()
    lattices()
    rng = Random(177)
    while out["packings"]<256:
        n = rng.randint(6,22)
        a = set()
        while len(a)<n:
            v = rng.randrange(64),rng.randrange(64)
            if all(norm(sub(v,u))>=4 for u in a):
                a.add(v)
        test(a)
    print(json.dumps(dict(out),indent=2,sort_keys=True))

