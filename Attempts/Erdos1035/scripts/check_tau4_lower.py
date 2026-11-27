"""Independent check of tau_4 >= 10 by direct embedding search (no isoperimetry).

Host G(s,t): 16 vertices, complement = K_{s,t} plus 16-s-t isolated vertices, i.e. cliques on the
s-side and on the t-side, no edges between them, and 16-s-t vertices adjacent to everything.
Q_4 is vertex-transitive, so the image of cube vertex 0000 may be restricted to one representative
of each orbit of Aut(G): one vertex of the s-side, one of the t-side, one universal vertex.

Positive control: K_{5,5} must be accepted (Q_4 found); K_{6,6} must be rejected.
The K_{6,6} case visits about 1.2e8 search nodes (roughly 80 s in CPython).
"""
import time

def cube_adj(n):
    N = 1 << n
    return [sum(1 << (v ^ (1 << i)) for i in range(n)) for v in range(N)]

def host(s, t, N=16):
    full = (1 << N) - 1
    adj = [full & ~(1 << v) for v in range(N)]
    for a in range(s):
        for b in range(s, s + t):
            adj[a] &= ~(1 << b)
            adj[b] &= ~(1 << a)
    return adj

def embeds(n, gadj, roots):
    N = 1 << n
    q = cube_adj(n)
    order = sorted(range(N), key=lambda v: (bin(v).count("1"), v))
    pos = {v: i for i, v in enumerate(order)}
    back = [[u for u in range(N) if (q[v] >> u) & 1 and pos[u] < pos[v]] for v in order]
    image = [0] * N
    full = (1 << N) - 1
    nodes = [0]

    def rec(i, used):
        if i == N:
            return True
        nodes[0] += 1
        v = order[i]
        cand = full & ~used
        for u in back[i]:
            cand &= gadj[image[u]]
        while cand:
            low = cand & -cand
            cand ^= low
            image[v] = low.bit_length() - 1
            if rec(i + 1, used | low):
                return True
        return False

    for r in roots:
        image[order[0]] = r
        if rec(1, 1 << r):
            return True, nodes[0]
    return False, nodes[0]

for (s, t) in [(5, 5), (6, 6)]:
    t0 = time.time()
    g = host(s, t)
    roots = [0, s] + ([s + t] if s + t < 16 else [])
    ok, nodes = embeds(4, g, roots)
    mindeg = min(bin(x).count("1") for x in g)
    print("complement K_{%d,%d}: min degree %d, Q_4 found: %s  (search nodes %d, %.1fs)"
          % (s, t, mindeg, ok, nodes, time.time() - t0), flush=True)
