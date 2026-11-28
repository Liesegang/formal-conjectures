"""Tree example: a random placement leaves dead places although every dense spot is small.

Model (independent choices, as in the heuristic of NOTES.md, section 18).
The vertices of Y are the leaves of a K-ary tree with `top` subtrees of depth `depth`.
Every tree node v has a family A_v of "coverers" of measure theta/n: a vertex of A_v is adjacent
to every leaf below v.  A place has n neighbouring labels; each label carries an independent
uniformly random vertex.  So every node is hit (some neighbour lies in A_v) independently with
probability h = 1 - (1 - theta/n)^n, and a leaf is available at the place iff no node on its
root path is hit.

The script estimates, by simulation of this branching process,
  * the probability that a place has no available leaf at all (a dead place), and
  * the variance of Phi = (number of available leaves) / (expected number),
and compares the first with the exact value q^top, where q is given by the recursion
q_0 = h, q_d = h + (1 - h) q_{d-1}^K (the probability that a subtree of depth d is dead).

Standard library only.  Usage: python tree_example.py [seed]
"""
import random
import sys


def alive_leaves(rng, K, depth, h):
    """Number of available leaves below one top node (the top node itself may be hit)."""
    if rng.random() < h:
        return 0
    if depth == 0:
        return 1
    total = 0
    for _ in range(K):
        total += alive_leaves(rng, K, depth - 1, h)
    return total


def dead_probability(K, depth, h):
    """Probability that a subtree of the given depth has no available leaf."""
    q = h
    for _ in range(depth):
        q = h + (1 - h) * q ** K
    return q


def run(rng, K, depth, top, theta, n, trials):
    h = 1 - (1 - theta / n) ** n
    expected = top * (K ** depth) * (1 - h) ** (depth + 1)
    dead = 0
    s1 = 0.0
    s2 = 0.0
    for _ in range(trials):
        z = sum(alive_leaves(rng, K, depth, h) for _ in range(top))
        if z == 0:
            dead += 1
        phi = z / expected
        s1 += phi
        s2 += phi * phi
    mean = s1 / trials
    var = s2 / trials - mean * mean
    q = dead_probability(K, depth, h)
    print(f"K={K} depth={depth} top={top} theta={theta} n={n}: h={h:.4f}, "
          f"dead places {dead}/{trials} = {dead / trials:.5f}, exact value q^top = {q ** top:.5f} "
          f"(q = {q:.4f}), mean Phi = {mean:.3f}, Var Phi = {var:.3f}")


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    rng = random.Random(seed)
    n = 1000
    # top = number of top subtrees (about 1/delta); every node family has measure theta/n
    for (K, depth, top, theta) in [(3, 6, 4, 1.0), (3, 6, 8, 1.0), (4, 5, 4, 1.0),
                                   (4, 5, 4, 0.5), (4, 5, 8, 0.5), (8, 3, 4, 0.5),
                                   (8, 3, 4, 0.2)]:
        run(rng, K, depth, top, theta, n, 20000)


if __name__ == "__main__":
    main()
