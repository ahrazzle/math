"""Table of permitted total deficits S for a full central layer (a <= b).

Each entry is an upper bound on possibilities. Sharpness for a prescribed
height or for an individual deficit is not required by the proof.
"""
from itertools import product

TARGETS = (1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19)


def table(a, b):
    assert 2 <= a <= b
    out = {m: set() for m in TARGETS}
    out[5] = {1}
    out[10] = {2}
    out[11] = {2}
    out[14] = {3} if b >= 3 else set()
    out[16] = {3, 4}
    out[17] = {3}
    out[19] = {4} if b >= 3 else set()
    if a <= 4:
        out[17].add(5)
    if a <= 3:
        out[14].add(4)
        out[19].add(5)
    if a == 2:
        out[11].add(3)
        out[17].add(4)
        if b >= 3:
            out[16].add(5)
            out[17].add(7)
    if (a, b) == (2, 2):
        out[8].add(3)
        out[13].add(4)
        out[14].add(5)
        out[16].add(6)
        out[19].add(6)
    if (a, b) == (2, 3):
        out[11].add(4)
        out[13].add(5)
        out[14].add(7)
        out[17].add(6)
        out[19].update((6, 7, 8))
    if (a, b) == (2, 4):
        out[14].add(5)
        out[16].add(6)
        out[17].add(8)
        out[19].update((6, 9))
    if (a, b) == (2, 5):
        out[17].add(6)
        out[19].add(7)
    if (a, b) == (3, 3):
        out[14].add(5)
        out[19].update((6, 7))
    if (a, b) == (3, 4):
        out[17].add(6)
    return out


def combine(a, b, signatures):
    """Combine two independent caps and allow up to three missing cells."""
    entries = {m: set() for m in TARGETS}
    for (i, p), (j, q), k in product(signatures, signatures, range(4)):
        m = i + j + 6*k
        if m in entries:
            entries[m].add(p + q + k)
    assert entries == table(a, b), (a, b, entries, table(a, b))
    return [[m, sorted(values)] for m, values in entries.items() if values]
