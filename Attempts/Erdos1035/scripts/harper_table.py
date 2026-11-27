"""Biclique (vertex-isoperimetric) obstructions for Erdos 1035.

If the complement H of the host contains K_{s,t} with t > 2^n - h_n(s), where
h_n(s) = min{|A u N(A)| : A subset of V(Q_n), |A| = s}, then Q_n is not a subgraph of the host.
h_n(s) is taken from Harper's theorem (initial segments of the simplicial order are optimal);
for n <= 5 it is cross-checked against exhaustive search in verify_small.py.
Output: for each n the smallest max degree Delta of such an H, and the bound c <= (Delta+1)/2^n.
"""
from fractions import Fraction
import itertools

def simplicial_order(n):
    verts = []
    for w in range(n + 1):
        for comb in itertools.combinations(range(n), w):   # lex order: sets containing 0 first
            verts.append(sum(1 << i for i in comb))
    return verts

def harper(n):
    N = 1 << n
    order = simplicial_order(n)
    h = [0] * (N + 1)
    mask = 0
    for s, v in enumerate(order, start=1):
        mask |= 1 << v
        for i in range(n):
            mask |= 1 << (v ^ (1 << i))
        h[s] = bin(mask).count("1")
    return h

for n in range(3, 15):
    N = 1 << n
    h = harper(n)
    best = None
    for s in range(1, N):
        t = N - h[s] + 1          # K_{s,t} cannot be avoided
        if t < 1 or s + t > N:
            continue
        d = max(s, t)
        if best is None or d < best[0]:
            best = (d, s, t)
    d, s, t = best
    print("n=%2d N=%5d  K_{%d,%d}  Delta=%d  min degree of host=%d  c <= %s = %.4f"
          % (n, N, s, t, d, N - 1 - d, Fraction(d + 1, N), (d + 1) / N))
