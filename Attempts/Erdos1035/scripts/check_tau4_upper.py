"""tau_4 <= 13: every graph H on 16 vertices with max degree <= 2 packs with Q_4.

It suffices to check the edge-maximal graphs with max degree <= 2: a disjoint union of cycles
(lengths >= 3) plus at most one extra component K_1 or K_2 (vertices of degree < 2 must be pairwise
adjacent, otherwise an edge could be added).
"""
import sys, time
sys.path.insert(0, ".")
from verify_small import contains_spanning_cube, complement

def partitions(total, minpart=3, maxpart=None):
    if maxpart is None:
        maxpart = total
    if total == 0:
        yield []
        return
    for p in range(min(total, maxpart), minpart - 1, -1):
        for rest in partitions(total - p, minpart, p):
            yield [p] + rest

t0 = time.time()
count = 0
bad = []
for extra in (0, 1, 2):            # 0: 2-factor, 1: plus K_1, 2: plus K_2
    for parts in partitions(16 - extra):
        edges = []
        base = 0
        for L in parts:
            edges += [(base + i, base + (i + 1) % L) for i in range(L)]
            base += L
        if extra == 2:
            edges.append((14, 15))
        g = complement(16, edges)
        ok = contains_spanning_cube(4, g)
        count += 1
        if not ok:
            bad.append((parts, extra))
print("maximal graphs with max degree <= 2 checked:", count)
print("non-packing ones:", bad)
print("elapsed %.1fs" % (time.time() - t0))
