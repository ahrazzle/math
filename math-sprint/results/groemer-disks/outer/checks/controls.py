"""Two strict counterexamples to stronger local statements, using rational bounds."""

from fractions import Fraction as F
from math import factorial
import json


def sin_bounds(x):
    # Alternating sine series. The magnitudes decrease for 0 <= x <= 43/20.
    terms = [(-1) ** i * x ** (2 * i + 1) / factorial(2 * i + 1) for i in range(12)]
    return sum(terms), sum(terms[:-1])


def examples():
    pi_lo, pi_hi = F(31415, 10000), F(31416, 10000)
    rt_lo = F(433, 250)
    if not rt_lo**2 < 3:
        raise ArithmeticError
    # A=2.15, x=y=2. Then a=4 sin(A/2) and M=2/sin(A).
    A = F(43, 20)
    lo, _ = sin_bounds(A)
    h, u = sin_bounds(A / 2)
    if not (A > pi_hi / 2 and 4 * h > 3 and lo > 0):
        raise ArithmeticError
    residual = 2 / lo - rt_lo + F(8, 5) * u + F(1, 10) - F(197, 100) * (A - pi_hi / 3)
    # Two isosceles right triangles, with the common hypotenuse radial.
    # Each I=pi/4 has zero p on its other radial leg, which has length 2.
    missing = 2 - rt_lo - F(191, 100) * pi_lo / 12
    if not (residual < F(-7, 1000) and missing < F(-23, 100)):
        raise AssertionError("control failed")
    return {"rate_1.97_residual_below": "-0.007", "unfunded_I_residual_below": "-0.23"}


if __name__ == "__main__":
    print(json.dumps(examples(), indent=2))
