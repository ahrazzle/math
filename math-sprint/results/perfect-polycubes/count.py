"""Count maximum-hull polycubes by lattice symmetry convention."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/"checks"))
from cores import count
from formulas import formula
from incidence import leading


def evaluate(d,n,rebuild=False):
    if d<=0 or n<=0:
        raise ValueError("Both dimension and cell count must be positive.")
    q,r = divmod(n-1,d)
    if n>d and d in (2,3,4) and not rebuild:
        profiles = json.loads((HERE/"checks"/"formulas.json").read_text())["profiles"]
        a,b = formula(profiles,d,n)
        method = "Theorem 6, evaluated from binomial coefficients"
    else:
        a,b = count(d,n)
        method = "unlabelled trees" if n<=d else "direct core expansion"
    from math import factorial
    # The sum of factorial-weighted elementary symmetric functions.
    e = [1]
    for w in [q+1]*r+[q]*(min(n-1,d)-r):
        e = [1]+[(e[k] if k<len(e) else 0)+w*e[k-1] for k in range(1,len(e)+1)]
    from fractions import Fraction
    volume = sum(Fraction(a_i,factorial(k)) for k,a_i in enumerate(e))
    return dict(dimension=d,cells=n,maximum_volume=str(volume),free=a,rotations=b,
                chiral_free_classes=b-a,method=method)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("dimension",type=int)
    cli.add_argument("cells",type=int,nargs="?")
    cli.add_argument("--rebuild",action="store_true",help="Regenerate the core list at this dimension")
    cli.add_argument("--leading",action="store_true",help="Compute L_d by the partition recurrence")
    a = cli.parse_args()
    if a.dimension<1:
        cli.error("Dimension must be positive")
    if a.leading:
        result = dict(dimension=a.dimension,L=leading(a.dimension))
    elif a.cells is None or a.cells<1:
        cli.error("Supply a positive cell count, or use --leading")
    else:
        result = evaluate(a.dimension,a.cells,a.rebuild)
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    main()

