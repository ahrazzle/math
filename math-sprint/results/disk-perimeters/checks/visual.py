"""Exact certificates for the numerical steps and independent geometric stress tests."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import asin, atan2, cos, dist, factorial, pi, sin, sqrt
from random import Random
import json, sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from lattice import solve


def atan_sum(q, n):
    return sum(F((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(n))


def exact():
    # Machin identity and alternating bounds.
    lo = F(314159,100000)
    assert lo < 16*atan_sum(5,6)-4*atan_sum(239,3)
    assert 16*atan_sum(5,7)-4*atan_sum(239,2) < F(22,7)
    assert F(1732,1000)**2 < 3 < F(17321,10000)**2
    # Oler and isoperimetry at the two triangular cutoffs and pentagonal cutoff.
    for p,hi in [(F(57321,10000),F(570,100)),(7,F(723,100))]:
        assert 1+F(p,2)+p*p/F(18) < hi
    assert F(5)-2*F(22361,10000) > F(72,100)**2 and F(22361,10000)**2>5
    assert 4+36/(2*F(1732,1000)*F(36,10)) < F(689,100)
    # The quadrilateral rows in the paper. Sides in hundredths.
    lower = F(147,16)
    for u in (F(21,10),F(13,10)):
        assert (F(7,2)-u)*((F(7,2)+u)/3)**3 < lower
    assert (F(157,100)*F(193,100))**2 < lower
    rows = [([200,186,184,130],[90,69,68,41]),
            ([202,184,184,130],[92,68,68,41]),
            ([210,176,176,138],[96,62,62,44])]
    for lengths,caps in rows:
        assert sum(lengths)==700 and sum(caps)<270
        for l,u in zip(lengths,caps):
            if l>=200:
                assert 90+60*F(l-200,100)<=u
            else:
                x = lo*u/180
                assert 0<x<lo/2
                assert sum((-1)**i*x**(2*i+1)/factorial(2*i+1) for i in range(4))>F(l,200)
    assert all(x*x+3*(F(11,4)-x)**2/4<4 for x in (1,F(7,4)))
    # Numerical margins for the separate parametric hull extension, Section 8.
    x = 151*lo/720
    assert (4*(x-x**3/6))**2>4*F(149,100)
    assert 6*(2-F(17321,10000))/(F(22,7))>F(51,100)
    assert 2*(1-(F(22,7)/12)**2/2)-F(17321,10000)>F(19,100)
    return [sum(caps) for _,caps in rows]


def nine():
    # Exact directed bounds for Section 8. Arguments are in degrees.
    lo,hi = F('3.14159'),F('3.14160')
    assert lo < 16*atan_sum(5,6)-4*atan_sum(239,3)
    assert 16*atan_sum(5,7)-4*atan_sum(239,2) < hi
    def trig(x,n):
        return sum(F((-1)**((k-(n%2))//2),factorial(k))*x**k for k in range(n%2,n+1,2))
    def s(x):
        return trig(lo*x/180,11)
    def c(x):
        return trig(hi*x/180,10)
    def tan_up(x):
        return trig(hi*x/180,13)/c(x)

    l,u = F('1.732050'),F('1.732051')
    assert l*l < 3 < u*u
    p = 6+u
    amin = (8-p/2)*l/2
    assert 1+p/2+p**2/18<9 and amin>F('3.58012')
    assert F('1.41421')**2 < 2
    assert (p-F('2.862'))**2 < F('7.16')*8*F('.41421')
    v = F('2.565')
    assert (p/2-v)*((p/2+v)/3)**3 < F('3.58012')**2
    assert p-5<F('2.733')
    # Angular spacing thresholds and cap dimensions.
    assert 1/s(70)<F('1.065') and 1/s(70)-s(70)<F('.13')
    assert 2*trig(hi*55/360,13)<s(70)
    assert tan_up(20)<F('.365') and F('.365')**2+F('.93')**2<1
    assert F('.365')**2+F('.07')**2<F('.4')**2
    R=v/2
    assert 2*R*trig(hi*45/360,13)<1
    assert R-1/R<F('.504')
    assert (R**2+F('.504')**2-1)/(2*R)<F('.352')
    assert F('.704')**2+F('.504')**2<1 and ((v-1)/2)**2+F('.6')**2<1
    assert F(3,2)/(2*F('.6'))<lo/2
    # Short-edge interpolation and the radian estimate at the final knot.
    assert 120/(2-u)<448 and 180/(l-1)<120/(2-l)
    for m in (4,5):
        H=180+60*m
        assert 72*(m+1)<H-448*F('.10')
        for d,t in [(F('1.9'),72),(F('1.98'),82)]:
            assert d/2<s(t) and 4*t+70*(m-3)<H-448*(2-d)
    assert hi*29/180<F('.51')
    assert F(1,4)/(1-F('.51')**2/8)<F('.26')
    assert F('.26')*F('.51')**2<F('.07')
    assert F('.61')**2*(4-F('1.07')**2)>1
    assert F('.142')**2>F('.02')
    assert 5*F('.61')*F('.26')*F('.51')+hi*448*F('.142')/360 < 1
    # Convexity, monotonicity and upper endpoints for the long-edge estimate.
    assert 2*(100*lo/360)**2>1 and F('2.862')*51*hi/360*tan_up(35)<1
    rows = [
        ('0','60','1.310','1',30,41,[3,4,5]),
        ('.733','23.35','1.791','1.83',61,64,[3]),
        ('.1','55','1.368','1.14',34,44,[4]),
        ('.1','69.9','1.563','.68',34,52,[4]),
        ('.862','31.038','1.971','1.71',69,81,[4]),
        ('.565','31.75','1.667','1.70',52,57,[5])]
    for E,M,X,Y,A,D,ms in rows:
        e,t,z,w=map(F,[E,M,X,Y])
        assert t==60-50*e or t==75-51*e
        assert (2+e)/c(t/2)-1<z<2
        assert e*z<w and (w<2*c(t) or (t==60 and w==1))
        assert (2+e)*tan_up(t/2)<2
        assert (1+e<2*s(A) or (e==0 and A==30)) and z<2*s(D)
        for m in ms:
            a={3:163,4:204,5:245}[m]
            assert a*(u-1)<30*(m+1)
            assert m*(A-30)<=a*e and m*(D-30)<=a*e+t
            assert (m*t>=m*180-(180+60*m)-a*e or
                (m>=4 and e<=F('.565') and t>=180+2*(90+90*e)+(m-3)*90-(180+60*m)-a*e))
    pts=solve(9)
    assert pts["perimeter"]=="6 + 1*sqrt(3)"
    assert pts["points"]==[(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1)]
    # Section 9. Side cutoffs and construction.
    assert 5*l/2 > F('4.33')
    assert F('8.66')*lo > (8-F('2.862'))**2
    assert v**2+1<(v+F('.19'))**2
    assert F('8.19')**2<8*l*(F('4.33')+v/4)
    pts10=solve(10)
    assert pts10["perimeter"]=="8 + 0*sqrt(3)"
    assert set(pts10["points"])==set(pts["points"])|{(0,1)}
    return dict(endpoint_rows=len(rows),witness=pts,ten=pts10)


def stress_nine():
    rng=Random(8953)
    stats=Counter()
    def test(d,points):
        m=len(points)
        r=sqrt(3)-1
        a,b=30*(m+1)/r,120/(1-r)
        assert min(dist(u,v) for u,v in combinations(points+[(0,0),(d,0)],2))>=1-1e-10
        vals=sorted([atan2(d*y,x*(x-d)+y*y)*180/pi for x,y in points],reverse=True)
        if d<=2:
            assert vals[1]<=90+1e-7
            if m>=4:
                assert vals[3]<=70+1e-7
        elif d<=2.565:
            assert vals[1]<=90+90*(d-2)+1e-7
            if m>=4:
                assert vals[3]<=90+1e-7
        u=d-1
        assert sum(vals)<=30*(m+1)+a*u+(b-a)*max(0,min(1,u)-r)+1e-7
        stats[m]+=1
    for m,D in [(3,2.733),(4,2.862),(5,2.565)]:
        for j in range(4000):
            d=rng.uniform(1,D)
            pts=[]
            while len(pts)<m:
                p=(rng.uniform(-.8,d+.8),rng.uniform(.00001,3.5))
                if all(dist(x,p)>=1 for x in pts+[(0,0),(d,0)]):
                    pts.append(p)
            test(d,pts)
        for i in range(201):
            d=2+.565*i/200
            x=(d-1)/2
            y=sqrt(1-x*x)
            test(d,[(x,y),(d-x,y),(d/2,y+sqrt(3)/2), (d/2-1,y+sqrt(3)/2),
                    (d/2+1,y+sqrt(3)/2)][:m])
    return {str(k):v for k,v in stats.items()}


def cross(u,v,w):
    return (v[0]-u[0])*(w[1]-u[1])-(v[1]-u[1])*(w[0]-u[0])


def hull(pts):
    def half(seq):
        out = []
        for p in seq:
            while len(out)>1 and cross(out[-2],out[-1],p)<=0:
                out.pop()
            out.append(p)
        return out[:-1]
    p = sorted(pts)
    return half(p)+half(p[::-1])


def qdist(x,y):
    a,b = x[0]-y[0],x[1]-y[1]
    return a*a+a*b+b*b


def witnesses():
    pts=[(0,0),(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1),(1,1)]
    out = {}
    for n in range(5,9):
        p = pts[:n]
        assert min(qdist(*pair) for pair in combinations(p,2))==1
        a = hull(p)
        sq = sorted(qdist(u,v) for u,v in zip(a,a[1:]+a[:1]))
        assert sq=={5:[1,1,1,4],6:[1,1,1,1,3],7:[1]*6,8:[1]*3+[4,4]}[n]
        out[str(n)] = dict(points=p,hull_steps_squared=sq)
    return out


def check(d,points):
    endpoints = [(0,0),(d,0)]
    assert min(dist(a,b) for a,b in combinations(endpoints+points,2))>=1-1e-10
    assert all(y>0 for _,y in points)
    value = sum(atan2(d*y,x*(x-d)+y*y) for x,y in points)
    v = asin(d/2) if d<=2 else pi/2+pi*(d-2)/3
    assert d<=2 or len(points)==3
    assert value <= (len(points)+1)*v+1e-9


def stress():
    rng = Random(692047)
    out = Counter()
    for i in range(8000):
        d = 1+rng.random()
        m = 2+i%4
        if i%3==0:
            d = 2+.75*rng.random()
            m = 3
        pts = []
        while len(pts)<m:
            p = rng.uniform(-1.65,d+1.65),rng.uniform(.00001,3)
            if all(dist(u,p)>=1 for u in pts+[(0,0),(d,0)]):
                pts.append(p)
        check(d,pts)
        out["long_random" if d>2 else "short_random"]+=1
    # Unit links to A and B. The two-observer and three-observer near equality cases.
    for i in range(61):
        t = pi/6+i*pi/360
        d = 2*sin(t)
        g = pi/2-t
        O = (sin(t),cos(t))
        check(d,[O,(O[0],O[1]+1)])
        out['circle_controls']+=1
        for j in range(1,31):
            a = g+j*pi/90
            P = cos(a),sin(a)
            for k in range(1,31):
                b = g+k*pi/90
                R = d-cos(b),sin(b)
                c = dist(P,R)
                if c<1-1.e-11:
                    continue
                check(d,[P,R])
                out['contact_pairs']+=1
                if c>2 or a+b<pi:
                    continue
                h = sqrt(max(0,1-c*c/4))
                Q = (P[0]+R[0])/2-h*(R[1]-P[1])/c,(P[1]+R[1])/2+h*(R[0]-P[0])/c
                if min(dist(Q,(0,0)),dist(Q,(d,0)))<1-1.e-11:
                    continue
                check(d,[P,R,Q])
                out['contact_triples']+=1
                if dist(Q,O)<1-1.e-9 and max(dist(P,O),dist(R,O))<1-1.e-9:
                    out['strictly_inside_triples']+=1
    # Both directions on one side of the upper vertical, before reflecting.
    for i in range(1,101):
        u = i/2000
        O = (.5,sqrt(3)/2)
        pts = [(O[0]+.99*sin(t),O[1]+.99*cos(t)) for t in [u,1.35+u]]
        check(1,pts)
        check(1,[(1-pts[0][0],pts[0][1]),pts[1]])
        out['reflections']+=1
    return dict(out)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    print(json.dumps(dict(nine=nine(),nine_trials=stress_nine(),row_caps=exact(),witnesses=witnesses(),angles=stress(),lattice_table=[[n,r["p"],r["c"],r["k"]] for n in range(3,54) for r in [solve(n)]]),
                     indent=2,sort_keys=True))

