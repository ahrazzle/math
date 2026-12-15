"""Regression tests for the combined query interface. Run without -O."""
import json
from random import Random
import spectrum as api


def run():
    rng = Random(12052026)
    targets = set()
    for n in range(1,15):
        for m in range(-1,api.maximum(n)+2):
            targets.add((n,m))
    assert api.missing(12)==[1,2,3,4,5,7,8,10,11]
    assert api.missing(13)==[1,2,4,5,7,10]
    assert api.missing(69)==[1,2,4,7,10,13,19]
    for m,first in [(14,18),(16,119),(17,82),(19,69)]:
        assert not api.occurs(first,m)
        assert all(api.occurs(n,m) for n in range(12,first))
    for n in (15,16,17,18,19,21,28,45,68,69,70,74,75,77,81,82,83,95,
              117,118,119,120,144,400,839,852,853,854,1000,2048):
        top = api.maximum(n)
        for m in [3,5,14,16,17,19,20,21,22,23,24,25,26,27,
                  18*n-283,18*n-282,18*n-281,
                  20171-6*n,20172-6*n,20173-6*n,
                  *(top-k for k in (0,1,2,3,(n+9)//3+1,(n+9)//3+2)),
                  *(rng.randrange(20,top+1) for _ in range(5))]:
            targets.add((n,m))
    targets.update((10000,m) for m in [17,20,21,18*10000-282,18*10000-281,
                                       api.maximum(10000)-1])
    targets.update([(144,60000),(70,19),(69,19)])
    counts = {"queries":len(targets),"absent":0,"examples":0,"paths":0,
              "remeasured_from_cells":0}
    for n,m in sorted(targets):
        w = api.witness(n,m)
        if w is None:
            assert not api.occurs(n,m)
            counts["absent"] += 1
            continue
        counts["examples"] += 1
        if "paths" in w:
            counts["paths"] += 1
            if n<=30:
                api.low.check(set(w["cells"]),n,m)
                counts["remeasured_from_cells"] += 1
    return counts


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Python assertions required")
    print(json.dumps(run(),indent=2))
