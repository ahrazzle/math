# Separately invert the cut count and find all included pairs using a size-first loop.
import bisect
from math import isqrt

C = [0]
for r in range(1, 600):
    C.append(C[-1] + 12 * ((r + 5) // 6))


def inv(n, k):
    return bisect.bisect_right(C, k * k + 6 * k + 12 - 12 * n) - 1


def pairs():
    count = 0
    for n in range(3, (479 * 479 + 6 * 479 + 12) // 12 + 1):
        l = isqrt(12 * n - 3)
        l = l + int(l * l != 12 * n - 3) - 3
        starter = inv(n, l)
        for k in range(l, min(479, 2 * l) + 1):
            if 5 * (k - l) <= inv(n, k) - starter:
                count += 1
    return count


count = pairs()
if count != 361965:
    raise ArithmeticError(count)
print("Independent count by bisection", count)
