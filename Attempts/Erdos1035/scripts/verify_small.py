"""Small-case checks for Erdos problem 1035 (spanning hypercube Q_n under a minimum-degree condition).

tau_n := least d such that every graph on 2^n vertices with minimum degree >= d contains Q_n.

Checks performed (all exhaustive, standard library only):
  1. Q_3 is not contained in K_8 - (C_3 + C_5)            (so tau_3 >= 6)
  2. vertex-isoperimetric table of Q_4: min |N[A]| for every size |A|
     -> complete bipartite graphs K_{s,t} inside the complement that cannot be avoided
     -> tau_4 >= 10
  3. the same for Q_5 and |A| = 9 (min |N[A]| = 23)        (K_{9,10} obstruction, c <= 11/32)
"""
import itertools
import sys
import time


def cube_adj(n):
    """adjacency bitmasks of Q_n on vertices 0..2^n-1"""
    N = 1 << n
    return [sum(1 << (v ^ (1 << i)) for i in range(n)) for v in range(N)]


def contains_spanning_cube(n, gadj):
    """exhaustive backtracking: is Q_n a (spanning) subgraph of the graph with adjacency masks gadj?"""
    N = 1 << n
    q = cube_adj(n)
    order = sorted(range(N), key=lambda v: (bin(v).count("1"), v))
    pos = {v: i for i, v in enumerate(order)}
    back = [[u for u in range(N) if (q[v] >> u) & 1 and pos[u] < pos[v]] for v in order]
    image = {}
    full = (1 << N) - 1

    def rec(i, used):
        if i == N:
            return True
        v = order[i]
        cand = full & ~used
        for u in back[i]:
            cand &= gadj[image[u]]
        while cand:
            low = cand & -cand
            y = low.bit_length() - 1
            cand ^= low
            image[v] = y
            if rec(i + 1, used | low):
                return True
        return False

    return rec(0, 0)


def complement(N, hedges):
    adj = [((1 << N) - 1) & ~(1 << v) for v in range(N)]
    for a, b in hedges:
        adj[a] &= ~(1 << b)
        adj[b] &= ~(1 << a)
    return adj


def min_closed_nbhd(n, size, fix_zero=True):
    """min over A subset of V(Q_n), |A| = size, of |A union N(A)| (exhaustive; uses vertex-transitivity)."""
    N = 1 << n
    q = cube_adj(n)
    closed = [q[v] | (1 << v) for v in range(N)]
    best = [N + 1]
    popcount = int.bit_count

    def rec(start, left, mask):
        if left == 0:
            c = popcount(mask)
            if c < best[0]:
                best[0] = c
            return
        # at least `left` more vertices needed from start..N-1
        for v in range(start, N - left + 1):
            rec(v + 1, left - 1, mask | closed[v])

    if fix_zero:
        rec(1, size - 1, closed[0])
    else:
        rec(0, size, 0)
    return best[0]


def main():
    t0 = time.time()
    # 1. Q_3 vs K_8 - (C_3 + C_5)
    hedges = [(0, 1), (1, 2), (0, 2)] + [(3 + i, 3 + (i + 1) % 5) for i in range(5)]
    g = complement(8, hedges)
    degs = sorted(bin(x).count("1") for x in g)
    print("n=3: K_8-(C_3+C_5) degrees", degs, "contains Q_3:", contains_spanning_cube(3, g))
    # sanity: the complete graph and a known positive case
    print("n=3: K_8 contains Q_3:", contains_spanning_cube(3, complement(8, [])))
    perfect = [(2 * i, 2 * i + 1) for i in range(4)]
    print("n=3: K_8 - perfect matching contains Q_3:", contains_spanning_cube(3, complement(8, perfect)))

    # 2. Q_4 isoperimetric table
    print("n=4: s, min|N[A]|, largest t with K_{s,t} avoidable (= 16 - min|N[A]|)")
    for s in range(1, 9):
        m = min_closed_nbhd(4, s)
        print("   s=%d  min|N[A]|=%d  t_max=%d" % (s, m, 16 - m))
    # host: cliques on A+S and B+S with |A|=|B|=6, |S|=4 -> min degree 9; contains Q_4 iff K_{6,6} avoidable
    print("n=4: K_{6,6} avoidable:", 16 - min_closed_nbhd(4, 6) >= 6, " (False => tau_4 >= 10)")

    # 3. Q_5, |A| = 9 and neighbours
    for s in (8, 9, 10):
        m = min_closed_nbhd(5, s)
        print("n=5: s=%d  min|N[A]|=%d  t_max=%d" % (s, m, 32 - m))
        sys.stdout.flush()
    print("elapsed %.1fs" % (time.time() - t0))


if __name__ == "__main__":
    main()
