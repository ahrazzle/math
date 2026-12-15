"""Read the run descriptions produced by search.cpp and compute exact volumes."""
import sys
from pathlib import Path
from collections import Counter
import json

sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"results"/"upper-spectrum"/"checks"))
from trees import measure

def check(lines):
    counts = Counter()
    for line in lines:
        data = iter(map(int,line.split()))
        n, bound, runs = next(data),next(data),next(data)
        assert 119<=n<=121 and 0<=bound<=16
        z = 0
        endpoints = []
        for _ in range(runs):
            length = next(data)
            for _ in range(next(data)):
                x,y = next(data),next(data)
                endpoints.extend([(x,y,z),(x,y,z+length-1)])
            z += length
        assert not list(data)
        m = measure([endpoints])-6*119
        counts[m] += 1
    print(json.dumps(dict(records=sum(counts.values()),histogram=dict(sorted(counts.items()))),indent=2))
    if not counts or counts[16]:
        raise SystemExit("empty search or potential witness")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    check(sys.stdin)
