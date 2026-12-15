"""Cross-check the path words and small polyiamonds without using slack or trees."""
from itertools import product, permutations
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


def signs(word):
    columns = [(1,0),(0,1),(-1,1)]
    hist = {}
    for bits in product((1,-1),repeat=len(word)-1):
        x=y=0
        points = [(0,0)]
        for i,s in zip(word,(1,)+bits):
            a,b = columns[i]
            x,y = x+s*a,y+s*b
            points.append((x,y))
        v = area(points)
        hist[v] = hist.get(v,0)+1
    return hist


# An up triangle has base (x,y), a down triangle the same unit box.
def adjacent(cell):
    x,y,d = cell
    for a,b in [(0,1),(1,0),(0,0)]:
        yield x+(2*d-1)*a,y+(2*d-1)*b,1-d


def vertices(cell):
    x,y,d = cell
    for a,b in [(0,1),(1,0),(d,d)]:
        yield x+a,y+b


def translate(S):
    a = min(x for x,y,d in S)
    b = min(y for x,y,d in S)
    return tuple(sorted((x-a,y-b,d) for x,y,d in S))


def free_key(S):
    # Map the cell graph to the origin by a side permutation. Rooting at
    # each possible cell accounts for both choices of its orientation.
    shapes = []
    for root in S:
        for p in permutations(range(3)):
            image = {root:(0,0,0)}
            todo = [root]
            for v in todo:
                q = list(adjacent(image[v]))
                for i,w in enumerate(adjacent(v)):
                    if w in S:
                        if w not in image:
                            image[w] = q[p[i]]
                            todo.append(w)
                        assert image[w]==q[p[i]]
            assert len(image)==len(S)
            shapes.append(translate(list(image.values())))
    return min(shapes)


def small():
    current = {((0,0,0),),((0,0,1),)}
    rows = []
    for n in range(1,12):
        highest = -1
        best = set()
        new = set()
        for S in current:
            A = area(v for t in S for v in vertices(t))
            if highest<A:
                highest = A
                best.clear()
            if A==highest:
                best.add(S)
            if n<11:
                for t in S:
                    for w in adjacent(t):
                        if w not in S:
                            new.add(translate(S+(w,)))
        k = len(set(free_key(S) for S in best))
        assert highest==(n*n+10*n+4)//12
        assert k==[1,1,1,1,3,5,5,11,19,5,25][n-1]
        rows.append([n,len(current),highest,k])
        current = new
    return rows


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    u,v = signs([0,1,0,1]),signs([0,1,0,2,0])
    assert max(u)==3 and max(v)==6
    print(json.dumps(dict(ABAB=u,ABACA=v,columns=["n","fixed","area","free_maximizers"],
                          census=small()),indent=2))

