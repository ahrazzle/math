"""Regenerate the census and check it against Part II, p. 126."""
import json
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from witnesses import check

BASE = Path(__file__).resolve().parent
GAPS = [None, [], [], [1,2], [1,2,3,4,5,7,8,9],
        [1,2,4,5,7,10,13,14,15,16],
        [1,2,3,4,5,7,8,11,13,14,17,20,21,23,26,27],
        [1,2,4,7,8,10,11,20,37,42],
        [1,2,4,5,7,8,10,19,53,58],
        [1,2,4,5,7,10,13,14],
        [1,2,3,4,5,7,8,13,14,17],
        [1,2,4,7,8,10,11,13,16]]


def main():
    with TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/"small")
        run(["g++","-std=c++17","-O3","-D_GLIBCXX_ASSERTIONS",
             str(BASE/"small.cpp"),"-o",exe],check=True)
        data = json.loads(run([exe],check=True,capture_output=True).stdout)
    assert data==json.loads((BASE/"small.json").read_text())
    assert [r["n"] for r in data]==list(range(1,12))
    for r in data:
        n = r["n"]
        top = ((n+8)//3)*((n+9)//3)*((n+10)//3)-9*(n+2)
        samples = r.pop("witnesses")
        assert set(map(int,samples))==set(range(top+1))-set(GAPS[n])
        for m,cells in samples.items():
            check(set(map(tuple,cells)),n,int(m))
        r.update(maximum=top,gaps=GAPS[n],checked=len(samples))
    print(json.dumps(data,indent=2))


if __name__=="__main__":
    main()
