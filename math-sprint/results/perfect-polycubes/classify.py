"""Read a JSON list of integer lower corners. Return a structural certificate."""
import json
import sys


def classify(cells):
    if not cells or not cells[0]:
        raise ValueError("Supply at least one nonempty coordinate vector")
    n,d = len(cells),len(cells[0])
    if not all(len(a)==d and all(type(i)==int for i in a) for a in cells):
        raise ValueError("All lower corners must be integer vectors in the same dimension")
    C = set(map(tuple,cells))
    if len(C)!=n:
        raise ValueError("Each cell must occur once")
    widths = [max(col)-min(col) for col in zip(*C)]
    edges = []
    graph = {v:[] for v in C}
    for x in C:
        for j in range(d):
            y = x[:j]+(x[j]+1,)+x[j+1:]
            if y in C:
                edges.append((x,j))
                graph[x].append(y)
                graph[y].append(x)
    todo = [min(C)]
    seen = set(todo)
    for v in todo:
        for u in graph[v]:
            if u not in seen:
                todo.append(u)
                seen.add(u)
    if len(seen)!=n:
        raise ValueError("The cells must be face-connected")
    tight = sum(widths)==n-1
    balanced = max(widths)-min(widths)<=1
    out = dict(n=n,d=d,widths=widths,tight=tight,balanced=balanced,perfect=False,maximum=False)
    if not tight:
        return out
    assert len(edges)==n-1
    deps = [set() for _ in range(d)]
    for j in range(d):
        cut = [x for x,i in edges if i==j]
        if not cut:
            continue
        for k in range(d):
            if k!=j and len({x[k] for x in cut})>1:
                deps[j].add(k)
    out["arrows"] = [[i,j] for i in range(d) for j in sorted(deps[i])]
    left = {i for i in range(d) if widths[i]}
    order = []
    while left:
        sources = left-set().union(*(deps[i] for i in left))
        if not sources:
            # Follow incoming edges to find a cycle, then shorten along chords.
            path = []
            u = min(left)
            while u not in path:
                path.append(u)
                u = min(i for i in left if u in deps[i])
            cycle = list(reversed(path[path.index(u):]))
            while True:
                m = len(cycle)
                chord = next(((i,j) for i in range(m) for j in range(2,m)
                              if cycle[(i+j)%m] in deps[cycle[i]]),None)
                if chord is None:
                    break
                i,j = chord
                cycle = (cycle*3)[i+j:i+m+1]
            assert len(cycle)>=2 and all(v in deps[u] for u,v in zip(cycle,cycle[1:]+cycle[:1]))
            out["obstruction_cycle"] = cycle
            return out
        i = min(sources)
        left.remove(i)
        order.append(i)
    out.update(perfect=True,maximum=balanced,source_order=order)
    return out


if __name__=="__main__":
    cells = json.loads(sys.argv[1]) if len(sys.argv)>1 else json.load(sys.stdin)
    print(json.dumps(classify(cells),indent=2))

