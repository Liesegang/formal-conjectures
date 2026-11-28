"""Slices example for the bipartite form of Erdos 1035 (n = 12, M = 2048).

X is cut into 8 slices of measure 1/8.  Every y in Y is joined in H' to two whole slices
(a non-antipodal pair of 3-bit labels), so every y has degree exactly M/4 in H'.  The degrees of
the vertices x are between 510 and 516, because 2048 is not a multiple of the 24 pairs.

The script compares two placements f of the even cube vertices:
  * uniform: a uniformly random bijection E -> X;
  * prefix : the slice of f(u) is the top three coordinates of u.
For each it builds the candidate graph (w ~ y iff no neighbour of w is mapped into D(y))
and reports the size of a maximum matching.  A perfect matching (2048) means that the
placement extends to a spanning copy of Q_12 avoiding H'.

Standard library only.  Usage: python slices_example.py [seed]
"""
import random
import sys
from collections import deque

N_DIM = 12
M = 1 << (N_DIM - 1)
SLICES = 8
SLICE_SIZE = M // SLICES

EVEN = [v for v in range(1 << N_DIM) if bin(v).count("1") % 2 == 0]
ODD = [v for v in range(1 << N_DIM) if bin(v).count("1") % 2 == 1]
EVEN_INDEX = {v: i for i, v in enumerate(EVEN)}
PAIRS = [(i, j) for i in range(SLICES) for j in range(i + 1, SLICES) if i ^ j != 7]
J_OF_Y = [PAIRS[y % len(PAIRS)] for y in range(M)]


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
                    # augment along the stack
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


def candidate_graph(slice_of_even):
    """slice_of_even[i] = slice of f(EVEN[i]).  Returns adjacency lists w -> list of y."""
    by_pair = {}
    for y, pair in enumerate(J_OF_Y):
        by_pair.setdefault(pair, []).append(y)
    adj = []
    alive_count = [0] * SLICES
    for w in ODD:
        hit = set()
        for k in range(N_DIM):
            hit.add(slice_of_even[EVEN_INDEX[w ^ (1 << k)]])
        for s in range(SLICES):
            if s not in hit:
                alive_count[s] += 1
        cand = []
        for pair, ys in by_pair.items():
            if pair[0] not in hit and pair[1] not in hit:
                cand.extend(ys)
        adj.append(cand)
    return adj, alive_count


def report(name, slice_of_even):
    adj, alive = candidate_graph(slice_of_even)
    empty = sum(1 for a in adj if not a)
    size = hopcroft_karp(adj, M, M)
    print(f"{name}: matching {size}/{M}, vertices w without candidates {empty}, "
          f"min over slices of #w alive {min(alive)} (cluster size {M // 4})")


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    rng = random.Random(seed)
    print(f"n = {N_DIM}, M = {M}, slices = {SLICES}, degree of every y in H' = {2 * SLICE_SIZE} = M/4")
    print(f"expected alive fraction for a uniform placement: (7/8)^12 = {(7 / 8) ** 12:.4f} < 1/4")
    perm = list(range(M))
    rng.shuffle(perm)
    report("uniform", [perm[i] // SLICE_SIZE for i in range(M)])
    report("prefix ", [v >> (N_DIM - 3) for v in EVEN])


if __name__ == "__main__":
    main()
