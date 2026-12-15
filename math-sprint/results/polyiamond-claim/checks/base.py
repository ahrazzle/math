"""Regenerate the exact induction base. No precomputed cases are read."""
import json
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory


def published(n):
    k,r = divmod(n,6)
    if n<=15:
        return [1,1,1,1,3,5,5,11,19,5,25,15,11,17,35][n-1]
    return [(3*k*k+2*k+5)//2,k*(k+9)//2,(3*k*k+4*k+6)//2,
            (3*k*k+27*k+4)//2,(k*k+2*k+3)//2,(3*k*k+29*k+14)//2][r]


def summarize(raw):
    rows = [list(map(int,line.split())) for line in raw.splitlines()]
    assert len(rows)==84
    for n,row in enumerate(rows,1):
        m,eq,ext,h,extra,bi,near,outside = row
        assert n==m and ext==published(n) and 0<=bi<=near<=eq
        assert outside==0
        if n>=6:
            assert h+extra==ext
    return dict(columns=["n","equality_up_to_four_leaves","extremal","H","H_plus_one",
                         "one_below_bimonotone","one_below","one_below_outside_family"],
                scope="The last three columns start at n=13.",
                equality_total=sum(r[1] for r in rows),
                extremal_from_6=sum(r[2] for r in rows[5:]),
                extremal_13_to_72=sum(r[2] for r in rows[12:72]),
                one_below_from_13=sum(r[6] for r in rows[12:]),rows=rows)


def main():
    with TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/"enumerate")
        src = Path(__file__).with_name("enumerate.cpp")
        run(["g++","-std=c++17","-D_GLIBCXX_ASSERTIONS","-O3",str(src),"-o",exe],check=True)
        out = run([exe],capture_output=True,text=True,check=True)
        return summarize(out.stdout)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    print(json.dumps(main(),indent=2))

