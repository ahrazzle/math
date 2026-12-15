"""Second area of edge-connected regular dodecagons of apothem one.

For n >= 3 the paper also predicts the largest open area-excess window
for exact disk contact graph recovery. The calculator reports both.
"""
import argparse
import json

from minimum import bound, centers, witness


def forbidden(d):
    if d < 0:
        raise ValueError("negative discriminant")
    while d and d % 9 == 0:
        d //= 9
    return d % 3 == 2


def frame(n, b):
    s, x, y, z = witness(n, b)
    # Cartesian positions are (2i+j, sqrt(3) j). Cut the rectangle by the two diagonals.
    p, q, l, h = s-y, s-z, x, s-y-z
    assert 0 <= min(l, h) and max(l, h) <= min(p, q)
    assert 2*(p+q)-l-h == b
    assert 2*(p+1)*(q+1)-l*(l+1)-h*(h+1) == 2*n
    return dict(cuts=[s, x, y, z], rectangle=[p, q, l, h],
                vertices=[[0, l], [l, 0], [p, 0], [p, q-h], [p-h, q], [0, q]])


def square(n, emit_centers):
    # Each pair [a,b] means a + b*sqrt(3) in Euclidean coordinates.
    corners = [(0,0,0), (2,0,0), (2,2,0), (0,2,0)]
    if n >= 5:
        corners.insert(3, (1,2,1))
    if n == 6:
        corners.insert(1, (1,0,-1))
    out = dict(kind="square with external equilateral triangles", triangles=n-4,
               coordinate_rule="[a,b] denotes a+b*sqrt(3)",
               area=f"4 + {n-4}*sqrt(3)", perimeter=2*n,
               vertices=[[[x,0],[y,z]] for x,y,z in corners])
    if emit_centers:
        out["centers"] = out["vertices"]
    return out


def second(n, emit_centers=False):
    if n < 2:
        raise ValueError("need at least two sites")
    if n == 2:
        out = dict(n=n, best_steps=2, recovery_window="4*(sqrt(2)-1)",
                   second_dodecagon_area=None, minimum=frame(n,2),
                   note="All edge-connected pairs are congruent.")
        if emit_centers:
            out["minimum"]["centers"] = list(centers(out["minimum"]["cuts"]))
        return out
    if n < 14:
        p = bound(n)["steps"]
        gap = (1,2,2,2,1,1,1,1,2,1,3)[n-3]
        b = p+gap
        out = dict(n=n, best_steps=p, recovery_window=f"{gap}*(2-sqrt(3))",
                   second_dodecagon_area=f"12*tan(pi/12) + {2*b} + {2*(n-1)-b}*sqrt(3)",
                   minimum=frame(n,p), units=gap,
                   second_steps=None if n in (5,6) else b)
        if n not in (5,6):
            out["second"] = frame(n,b)
        if 4<=n<=6:
            out["square"] = square(n,emit_centers)
        if emit_centers:
            for key in ("minimum","second"):
                if key in out:
                    out[key]["centers"] = list(centers(out[key]["cuts"]))
        return out
    p = bound(n)["steps"]
    d = (p+4)**2 + 3 - 12*n
    gap = 2 if forbidden(d) else 1
    b = p+gap
    assert not forbidden((b+3)**2+3-12*n)
    out = dict(n=n, best_steps=p, next_discriminant=d, skips_one=gap == 2,
               recovery_window=f"{gap}*(2-sqrt(3))",
               second_dodecagon_area=f"12*tan(pi/12) + {2*b} + {2*(n-1)-b}*sqrt(3)",
               second_steps=b, minimum=frame(n, p), second=frame(n, b))
    if emit_centers:
        for name in ("minimum", "second"):
            out[name]["centers"] = list(centers(out[name]["cuts"]))
    return out


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("n", type=int)
    cli.add_argument("--centers", action="store_true")
    args = cli.parse_args()
    if args.n < 2:
        cli.error("n must be at least 2")
    print(json.dumps(second(args.n, args.centers), indent=2))
