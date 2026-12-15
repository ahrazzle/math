"""Optional independent stress test of the multi-layer charges in section 15.
Python 3.9+ and scipy.spatial.Delaunay. The catalog uses only the standard library.
The triangulator proposes simplices. Integer dot and cross products recheck local
angle predicates, and floating point evaluates the cost comparisons.
"""
from collections import Counter, defaultdict
from itertools import combinations
from math import atan2, cos, hypot, pi, sin, sqrt
from random import Random
import json
from scipy.spatial import Delaunay

alpha = 2-sqrt(3)
beta = 6*alpha/pi
q = 2-beta
tau = pi/3
stats = Counter()


def sub(a, b):
    return a[0]-b[0], a[1]-b[1]


def dot(a, b):
    return a[0]*b[0]+a[1]*b[1]


def cross(a, b):
    return a[0]*b[1]-a[1]*b[0]


def sides(t):
    return combinations(t, 2)


def test(points):
    n = len(points)
    tiles = {tuple(sorted(map(int, t))) for t in Delaunay(points).simplices}
    scale = 2/min(hypot(*sub(a, b)) for a, b in combinations(points, 2))
    adj = defaultdict(set)
    cot = {}
    length = {}
    area = {}
    small = {}
    for t in tiles:
        for e in sides(t):
            i, j = e
            k, = set(t)-set(e)
            a, b = sub(points[i],points[k]), sub(points[j],points[k])
            det = abs(cross(a,b))
            assert det > 0
            length[e] = scale*hypot(*sub(points[i], points[j]))
            area[t] = det*scale*scale/2
            cot[t,e] = dot(a,b), det
            adj[e].add(t)
            if dot(a,b) <= 0:
                small[t] = e
    assert set().union(*tiles)==set(range(n)) and len(tiles)==len(adj)-n+1
    for e, incident in adj.items():
        if len(incident)==2:
            u, v = incident
            p, r = cot[u,e]
            s, t = cot[v,e]
            assert p*t+s*r >= 0
        else:
            assert len(incident)==1
    initial = sum(area.values())+sum(length[e] for e in adj if len(adj[e])==1)
    stack = sorted(t for t,e in small.items() if len(adj[e])==1)
    while stack:
        t = stack.pop()
        if t not in tiles:
            continue
        tiles.remove(t)
        for e in sides(t):
            adj[e].remove(t)
            for u in adj[e]:
                if small.get(u)==e:
                    stack.append(u)
        assert not adj[small[t]]
        del adj[small[t]]
    edge_set = set(adj)
    high = set()
    outer = set()
    paired = set()
    requirements = defaultdict(float)
    charges = {}
    depths = {}

    def peel(nodes, es, ts, level):
        stats["nodes"] += 1
        stats["depth"] = max(stats["depth"],level)
        b = 3*len(nodes)-3-len(es)
        border = {e for e in es if len(adj[e] & ts)<2}
        rim = {v for e in border for v in e} if len(nodes)>1 else nodes
        inside = nodes-rim
        for v in rim:
            depths[v] = level
        if not inside:
            assert len(nodes)<=max(b, 1)
            return 0
        chords = {e for e in es-border if rim.issuperset(e)}
        k = 6*len(inside)-sum(v in inside for e in es for v in e)
        saving = max(0,k-len(chords))
        stats["chords"] += len(chords)
        stats["charged_layers"] += int(saving>0)
        if saving:
            for t in ts:
                m = len(inside.intersection(t))
                if m not in (1,2):
                    continue
                e = tuple(i for i in t if (i in inside)==(m==2))
                x, y = cot[t,e]
                w = (atan2(y,x)-tau)*(1 if m==1 else -1)
                if w <= 0:
                    continue
                if m==1 and e in chords:
                    requirements[t] = beta*w
                    stats["chord_demands"] += 1
                else:
                    requirements[t] = 2*beta*w
                    if m==1:
                        assert e in border and e not in high
                        high.add(e)
                        if len(adj[e])==1:
                            assert level==0
                            outer.add(e)
                        else:
                            u, = adj[e]-{t}
                            v, = set(u)-set(e)
                            assert depths[v]==level-1 and level>0
                            stats["shared"] += 1
        left = set(inside)
        while left:
            todo = [left.pop()]
            component = set(todo)
            while todo:
                z = todo.pop()
                for e in es:
                    if z in e:
                        for u in e:
                            if u in left:
                                left.remove(u)
                                todo.append(u)
                                component.add(u)
            child = {e for e in es if component.issuperset(e)}
            subtiles = {t for t in ts if component.issuperset(t)}
            saving += peel(component,child,subtiles,level+1)
        assert 12*len(nodes) <= (b+saving+3)**2+3
        return saving

    r0 = peel(set(range(n)),edge_set,tiles,0)
    for t in tiles:
        charges[t] = sum(min(2 if e in high else q,length[e]**2/4)*cot[t,e][0]/cot[t,e][1]
                         for e in sides(t))-sqrt(3)
    for e in high:
        assert not paired.intersection(adj[e])
        paired.update(adj[e])
        req = sum(requirements[t] for t in adj[e])
        cost = sum(charges[t] for t in adj[e])+(length[e]-2 if e in outer else 0)
        assert cost+1e-8 >= req
    assert all(charges[t]+1e-8 >= requirements[t] for t in tiles-paired)
    budget = sum(area[t]-sqrt(3) for t in tiles)
    budget += sum((2-len(adj[e]))*(length[e]-2) for e in edge_set)
    assert budget+1e-7 >= sum(requirements.values()) >= 4*alpha*r0-1e-7
    b = 3*n-3-len(edge_set)
    assert initial+1e-7 >= budget+2*sqrt(3)*(n-1)+alpha*b
    stats["instances"] += 1
    stats["points"] += n


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    g = Random(121013)
    for d in range(4, 9):
        for count in range(2, 9):
            pts = [(0,0)]
            for i in range(1,count+1):
                for j in range(i*d):
                    theta = 2*pi*(j+0.29*i)/(i*d)
                    r = 100000*i
                    pts.append((round(r*cos(theta))+g.randint(-100,100),
                                round(r*sin(theta))+g.randint(-100,100)))
            test(pts)
    for _ in range(210):
        test([(g.randrange(200000),g.randrange(200000)) for _ in range(g.randrange(25,160))])
    assert stats["chord_demands"] and stats["shared"]
    print(json.dumps(stats,indent=2,sort_keys=True))

