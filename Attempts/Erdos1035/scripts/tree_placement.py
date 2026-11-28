"""Tree example (NOTES.md, section 18): structured placement against random placement.

Instance.  X and Y have M = 2^m vertices.  Y is cut into 2^b blocks of size 2^(m-b); the blocks are
the leaves of a binary tree of depth b (the block index, read from the top bit, is the path).
Every tree node v at depth d0..b has a random family A_v of vertices of X (each vertex with
probability alpha); a vertex of A_v is adjacent in H' to every vertex of Y below v.  The nodes
above depth d0 have no family, so that no vertex of X is adjacent to more than about 2^(-d0) of Y
through one family.  In addition H' contains a random bipartite "background" graph of density c0.

(A first version of this script gave families to all depths from 1.  Then a vertex of a family
of depth 1 is adjacent to half of Y, and it can be put nowhere: the places near the half of the
cube reserved for that half of Y are all the places.  That instance violates the degree bound.)

Structured placement.  The places are the vertices of Q_m; the cell of a place is given by its
top b coordinates, and block q of Y is reserved for cell q.  A vertex x may be put on a place of
cell q only if x lies in no family A_v with v an ancestor of q or of a cell that differs from q
in one coordinate.  The script
  1. finds pools: a partition of X into the cells, respecting these rules (augmenting paths);
  2. puts each pool on its cell by a random bijection;
  3. for every cell, looks for a perfect matching between its places and its block of Y, where
     y may sit on w iff no vertex on w or on a neighbouring place is adjacent to y in H'.
Random placement.  For comparison X is put on the places by a uniformly random bijection, and a
maximum matching between all places and all of Y is computed.

Standard library only.  Usage: python tree_placement.py [seed]
"""
import random
import sys
from collections import deque


def random_mask(rng, size, prob):
    mask = 0
    for i in range(size):
        if rng.random() < prob:
            mask |= 1 << i
    return mask


def hopcroft_karp(adj, n_left, n_right):
    match_l = [-1] * n_left
    match_r = [-1] * n_right
    size = 0
    while True:
        dist = [-1] * n_left
        queue = deque()
        for a in range(n_left):
            if match_l[a] == -1:
                dist[a] = 0
                queue.append(a)
        found = False
        while queue:
            a = queue.popleft()
            for b in adj[a]:
                c = match_r[b]
                if c == -1:
                    found = True
                elif dist[c] == -1:
                    dist[c] = dist[a] + 1
                    queue.append(c)
        if not found:
            return size
        ptr = [0] * n_left
        for root in range(n_left):
            if match_l[root] != -1:
                continue
            stack = [root]
            while stack:
                a = stack[-1]
                if ptr[a] == len(adj[a]):
                    dist[a] = -1
                    stack.pop()
                    continue
                b = adj[a][ptr[a]]
                ptr[a] += 1
                c = match_r[b]
                if c == -1:
                    while stack:
                        a2 = stack.pop()
                        b_prev = match_l[a2]
                        match_l[a2] = b
                        match_r[b] = a2
                        b = b_prev
                    size += 1
                    break
                if dist[c] == dist[a] + 1:
                    stack.append(c)


def find_pools(rng, M, cells, cap, allowed_mask):
    """Assign every x to an allowed cell, at most `cap` per cell.  Returns cell_of or None."""
    cell_of = [-1] * M
    members = [[] for _ in range(cells)]
    order = list(range(M))
    rng.shuffle(order)
    allowed_cells = [[q for q in range(cells) if (allowed_mask[q] >> x) & 1] for x in range(M)]
    for x in order:
        # breadth-first search for an augmenting path x -> cell -> x' -> cell' ... -> free cell
        prev_cell = {}
        prev_x = {}
        queue = deque([x])
        seen_x = {x}
        target = None
        while queue and target is None:
            a = queue.popleft()
            for q in allowed_cells[a]:
                if q in prev_cell:
                    continue
                prev_cell[q] = a
                if len(members[q]) < cap:
                    target = q
                    break
                for a2 in members[q]:
                    if a2 not in seen_x:
                        seen_x.add(a2)
                        prev_x[a2] = q
                        queue.append(a2)
        if target is None:
            return None
        q = target
        while True:
            a = prev_cell[q]
            old = cell_of[a]
            if old != -1:
                members[old].remove(a)
            members[q].append(a)
            cell_of[a] = q
            if a == x:
                break
            q = old
    return cell_of


def run(rng, m, b, d0, alpha, c0):
    M = 1 << m
    n = m + 1
    cells = 1 << b
    s = 1 << (m - b)
    # families: node (depth, index) with index = top `depth` bits of the cell
    fam = {}
    for depth in range(d0, b + 1):
        for idx in range(1 << depth):
            fam[(depth, idx)] = random_mask(rng, M, alpha)
    anc_mask = []
    for q in range(cells):
        mask = 0
        for depth in range(d0, b + 1):
            mask |= fam[(depth, q >> (b - depth))]
        anc_mask.append(mask)
    background = [random_mask(rng, M, c0) for _ in range(M)]
    d_of_y = [anc_mask[y >> (m - b)] | background[y] for y in range(M)]
    deg_y = sum(bin(d).count("1") for d in d_of_y) / (M * M)
    deg_x = [0] * M
    for d in d_of_y:
        x = 0
        while d:
            if d & 1:
                deg_x[x] += 1
            d >>= 1
            x += 1
    print(f"m={m} b={b} d0={d0} alpha={alpha} c0={c0}: M={M}, {cells} cells of size {s}, "
          f"density of H' = {deg_y:.3f}, largest degree of a vertex of X = {max(deg_x) / M:.3f}")

    def neighbours(w):
        return [w] + [w ^ (1 << k) for k in range(m)]

    # ---------- structured placement ----------
    full = (1 << M) - 1
    allowed_mask = []
    for q in range(cells):
        excl = anc_mask[q]
        for j in range(b):
            excl |= anc_mask[q ^ (1 << j)]
        allowed_mask.append(full & ~excl)
    frac = sum(bin(a).count("1") for a in allowed_mask) / (cells * M)
    n_allowed = [0] * M
    for q in range(cells):
        a = allowed_mask[q]
        x = 0
        while a:
            if a & 1:
                n_allowed[x] += 1
            a >>= 1
            x += 1
    nowhere = sum(1 for c in n_allowed if c == 0)
    cell_of = find_pools(rng, M, cells, s, allowed_mask)
    if cell_of is None:
        print(f"  structured: allowed proportion {frac:.4f}; NO pools found; "
              f"vertices of X with no allowed cell: {nowhere}; "
              f"fewest allowed vertices of a cell: {min(bin(a).count('1') for a in allowed_mask)}")
    else:
        pools = [[] for _ in range(cells)]
        for x, q in enumerate(cell_of):
            pools[q].append(x)
        f = [0] * M
        for q in range(cells):
            rng.shuffle(pools[q])
            for i, x in enumerate(pools[q]):
                f[(q << (m - b)) | i] = x
        perfect = 0
        min_cand = M
        for q in range(cells):
            adj = []
            for i in range(s):
                w = (q << (m - b)) | i
                nb = 0
                for u in neighbours(w):
                    nb |= 1 << f[u]
                cand = [j for j in range(s) if d_of_y[(q << (m - b)) | j] & nb == 0]
                min_cand = min(min_cand, len(cand))
                adj.append(cand)
            if hopcroft_karp(adj, s, s) == s:
                perfect += 1
        print(f"  structured: allowed proportion {frac:.4f}; pools found; perfect matching in "
              f"{perfect}/{cells} cells; fewest candidates of a place = {min_cand}")

    # ---------- random placement ----------
    perm = list(range(M))
    rng.shuffle(perm)
    adj = []
    dead = 0
    for w in range(M):
        nb = 0
        for u in neighbours(w):
            nb |= 1 << perm[u]
        cand = [y for y in range(M) if d_of_y[y] & nb == 0]
        if not cand:
            dead += 1
        adj.append(cand)
    size = hopcroft_karp(adj, M, M)
    print(f"  random:     places without any candidate {dead}/{M}; maximum matching {size}/{M}")


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    rng = random.Random(seed)
    for (m, b, d0, alpha, c0) in [(10, 5, 3, 0.03, 0.03), (11, 6, 3, 0.03, 0.02),
                                  (12, 6, 3, 0.03, 0.03), (12, 7, 3, 0.03, 0.02),
                                  (12, 7, 4, 0.05, 0.02), (12, 7, 4, 0.08, 0.02)]:
        run(rng, m, b, d0, alpha, c0)


if __name__ == "__main__":
    main()
