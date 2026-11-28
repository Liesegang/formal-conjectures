"""Experiment for Erdos 1035, bipartite form.

Host: bipartite, sides X, Y of size M = 2^(n-1); Hc = bipartite complement, max degree <= c*M.
Scheme: put X on the even cube vertices one by one (weight order), then match the odd cube
vertices to Y by Hall.  An odd vertex w may take y iff no neighbour of w carries an Hc-neighbour of y.
mode 'random': each even vertex gets a uniformly random free x.
mode 'greedy': among K sampled free x, take the one maximising the product of the candidate-set
sizes of the n odd neighbours.
"""
import math, random, sys

def cube(n):
    N = 1 << n
    ev = sorted((v for v in range(N) if bin(v).count("1") % 2 == 0), key=lambda v: (bin(v).count("1"), v))
    od = [v for v in range(N) if bin(v).count("1") % 2 == 1]
    return ev, od

def make_h(kind, M, c, rng):
    """return P[x] = bitmask over Y of Hc-neighbours of x"""
    d = max(1, int(c * M))
    P = [0] * M
    if kind == "random":            # d-regular-ish random: union of d random perfect matchings
        ys = list(range(M))
        for _ in range(d):
            rng.shuffle(ys)
            for x in range(M):
                P[x] |= 1 << ys[x]
    elif kind == "biclique":        # disjoint complete bipartite blocks of size d, randomly labelled
        px, py = list(range(M)), list(range(M))
        rng.shuffle(px); rng.shuffle(py)
        for s in range(0, M, d):
            mask = 0
            for y in py[s:s + d]:
                mask |= 1 << y
            for x in px[s:s + d]:
                P[x] = mask
    elif kind == "mixed":           # half the degree from blocks, half random
        A = make_h("biclique", M, c / 2, rng); B = make_h("random", M, c / 2, rng)
        P = [a | b for a, b in zip(A, B)]
    elif kind == "twoscale":        # blocks of size d/2 and, on top, blocks of size d/2 in another labelling
        A = make_h("biclique", M, c / 2, rng); B = make_h("biclique", M, c / 2, rng)
        P = [a | b for a, b in zip(A, B)]
    return P

def run(n, c, kind, mode, K=64, seed=0):
    rng = random.Random(seed)
    N = 1 << n; M = N >> 1
    ev, od = cube(n)
    P = make_h(kind, M, c, rng)
    full = (1 << M) - 1
    C = {w: full for w in od}
    free = list(range(M))
    for u in ev:
        nb = [u ^ (1 << i) for i in range(n)]
        if mode == "random":
            j = rng.randrange(len(free))
        else:
            best, j = None, 0
            for t in rng.sample(range(len(free)), min(K, len(free))):
                p = P[free[t]]; cost = 0.0
                for w in nb:
                    cw = C[w]; tot = cw.bit_count(); left = tot - (cw & p).bit_count()
                    if left == 0:
                        cost = float("inf"); break
                    cost += math.log(tot / left)
                if best is None or cost < best:
                    best, j = cost, t
        a = free[j]; free[j] = free[-1]; free.pop()
        np_ = ~P[a]
        for w in nb:
            C[w] &= np_
    sizes = [C[w].bit_count() for w in od]
    # Kuhn matching with bitsets
    match_y = {}
    def try_w(w, seen):
        cand = C[w] & ~seen[0]
        while cand:
            low = cand & -cand; y = low.bit_length() - 1
            seen[0] |= low; cand ^= low
            if y not in match_y or try_w(match_y[y], seen):
                match_y[y] = w
                return True
            cand &= ~seen[0]
        return False
    sys.setrecursionlimit(100000)
    matched = sum(1 for w in sorted(od, key=lambda w: C[w].bit_count()) if try_w(w, [0]))
    return matched, M, min(sizes), sorted(sizes)[M // 2]

if __name__ == "__main__":
    n = int(sys.argv[1]); c = float(sys.argv[2])
    for kind in ("random", "biclique", "mixed", "twoscale"):
        for mode in ("random", "greedy"):
            m, M, mn, med = run(n, c, kind, mode)
            print(f"n={n} c={c} {kind:9s} {mode:7s}: matched {m}/{M}  min|C|={mn} median|C|={med}", flush=True)
