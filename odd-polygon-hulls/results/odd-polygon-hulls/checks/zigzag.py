"""Numerical checks for the odd-polygon hull note. Run with Python 3.9+.
No third-party packages. Coordinates use unit distance between adjacent centers.
These checks illustrate the construction. The proof does not depend on them.
"""
from cmath import exp
from math import pi, cos, sin, tan, isclose


def det(u, v):
    return (u.conjugate() * v).imag


def hull(points):
    pts = sorted(set(points), key=lambda z: (z.real, z.imag))
    def chain(seq):
        out = []
        for z in seq:
            while len(out) > 1 and det(out[-1]-out[-2], z-out[-1]) <= 0:
                out.pop()
            out.append(z)
        return out
    return chain(pts)[:-1] + chain(reversed(pts))[:-1]


def area(poly):
    return abs(sum(det(a, b) for a, b in zip(poly, poly[1:]+poly[:1]))) / 2


def build(k, n):
    assert k >= 5 and k % 2 and n >= k+2
    theta = pi/k
    m = n-2
    q = (m//k - 1)//2 * 2 + 1
    pairs, extra = divmod(m-k*q, 2)
    runs = [q + 2*(i < pairs) for i in range(k)]
    runs[-1] += extra
    steps = [0]
    for t, count in enumerate(runs):
        assert steps[-1] == t
        steps.extend(t+1-(i % 2) for i in range(count))
    centers = [0j]
    for i, s in enumerate(steps):
        assert s % 2 == i % 2
        centers.append(centers[-1]+exp(1j*theta*s))
    radius = .5/cos(theta)
    cells = [[z+radius*exp(1j*theta*(i%2+2*j+1)) for j in range(k)]
             for i, z in enumerate(centers)]
    mids = [(a+b)/2 for a, b in zip(centers, centers[1:])]
    return runs, centers, cells, mids


def check(k, n):
    runs, centers, cells, mids = build(k, n)
    assert len(cells) == n
    theta = pi/k
    c = cos(theta/2)
    unit = k*tan(theta)/4
    alpha = c*c/(k*k*tan(theta)*tan(theta/2))
    for i, cell in enumerate(cells):
        assert isclose(area(cell), unit, rel_tol=1e-9)
        if i:
            common = [a for a in cell if min(abs(a-b) for b in cells[i-1]) < 1e-9]
            assert len(common) == 2 and isclose(abs(common[0]-common[1]), tan(theta))
        for j in range(i-1):
            assert abs(centers[i]-centers[j]) > 1/cos(theta)
    m = n-2
    assert all(isclose(abs(a-b), c) for a, b in zip(mids, mids[1:]))
    contact = area(hull(mids))/unit
    predicted = sum(runs[i]*runs[j]*sin((j-i)*theta)
                    for j in range(k) for i in range(j))*c*c/(2*unit)
    assert isclose(contact, predicted, rel_tol=1e-9)
    deficit = alpha*m*m-contact
    assert -1e-7 <= deficit <= c*c*k*k/unit + 1e-7
    if len(set(runs)) == 1:
        assert abs(deficit) < 1e-7
    full = area(hull([v for cell in cells for v in cell]))/unit
    D = .5 + .5/cos(theta)
    assert contact <= full <= contact+(2*D*c*m+pi*D*D)/unit+1e-7
    return alpha, contact, full


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions by running without -O')
    count = 0
    print(' k    n       alpha    midpoint/m^2    full/n^2')
    for k in range(5, 26, 2):
        for n in range(k+2, 5*k+3):
            alpha, contact, full = check(k, n)
            count += 1
            if n == 3*k+2:
                print(f'{k:2d} {n:4d}  {alpha:10.7f}    {contact/(n-2)**2:10.7f}   {full/n**2:10.7f}')
    print(f'All {count} constructions passed.')
