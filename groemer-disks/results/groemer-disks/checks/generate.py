"""Generate small frames and packed arithmetic witnesses for Lean. Standard library."""
from math import isqrt
from pathlib import Path
import sys

def seeds():
    best={}
    for p in range(1,16):
        for q in range(p,16):
            for a in range(p+1):
                for b in range(a+1):
                    n=(p+1)*(q+1)-(a*(a+1)+b*(b+1))//2
                    if 3<=n<=90 and 2*(p+q)-a-b==isqrt(12*n-4)-2:
                        best.setdefault(n,4096*p+256*q+16*a+b)
    return [best[n] for n in range(3,91)]

def table():
    N=14000
    vals=[None]*N
    for x in range(isqrt(N)+1):
        for y in range(isqrt(N//3)+1):
            for z in range(y+1):
                d=x*x+3*y*y+3*z*z
                if d<N and vals[d] is None:
                    vals[d]=x+128*y+16384*z
    for d,a in enumerate(vals):
        if a is None:
            b,j=d,0
            while b and b%9==0:
                b//=9
                j+=1
            assert b%3==2
            vals[d]=127+128*j
    return [sum(vals[k+i]<<(21*i) for i in range(100)) for k in range(0,N,100)]

def output():
    return """module
public import GroemerDisks.Groemer
@[expose] public section
namespace GroemerDisks.Plane.Net.Arithmetic

-- Rebuild with checks/generate.py. The kernel checks all digits in Tables.lean.
def seedData : List ℕ := """+str(seeds())+"""

def blocks : List ℕ := [
  """+",\n  ".join(hex(v) for v in table())+"""]

end GroemerDisks.Plane.Net.Arithmetic
"""

if __name__=="__main__":
    target=Path(__file__).resolve().parents[1]/"lean"/"GroemerDisks"/"Witnesses.lean"
    s=output()
    if "--check" in sys.argv:
        if s!=target.read_text():
            raise SystemExit("Witness source mismatch")
        print("Reproduced all packed witnesses")
    else:
        target.write_text(s)
