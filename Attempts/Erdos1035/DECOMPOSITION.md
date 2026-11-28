# A decomposition with marks (Lemma M)

Status: human-style proof written by an AI on 2026-11-28. **Formalized in Lean on 2026-11-28**
(`Decomposition.lean`, `exists_marked_partition`; the Lean proof is organized differently, see the last
remark). A second AI agent
refereed it (every step reconstructed; the procedure of the proof run for about 177 000 steps on random
and planted graphs with every claim asserted in exact arithmetic; the cleaning step checked on all small
graphs) and found the lemma correct as stated. Its corrections for two degenerate cases are included. No
human has checked it. It is a stronger form of Lemma D* of `STRUCTURED_CASE.md`: it also bounds, for
every single vertex, how often the vertex is split off, and it shows that very small parts are rare. It is
used in `POLYNOMIAL_BOUND.md`. It does not settle Erdős 1035.

## Setting

Let X be a set of size M, let Y be a finite non-empty set and let H′ ⊆ X × Y. Write P(x) ⊆ Y and
D(y) ⊆ X for the neighbourhoods. Let δ > 0 and assume |D(y)| ≤ δM for every y ∈ Y. Fix

0 < η₂ ≤ 1/4,  η₀ = η₂/8,  κ > 0 with κM ≥ 1,  0 < φ ≤ 1/2.

A *marked partition* is a partition 𝒫 of Y together with a set Mk(T) ⊆ X for every part T. For a part T
put

Ex(T) = Mk(T) ∪ { x : |P(x) ∩ T| ≥ η₀·|T| }.

The vertices of Ex(T) are the ones that will be kept away from the places reserved for T.

## Statement

**Lemma M.** There is a marked partition 𝒫 of Y with the following properties. Let
ν = 2δ/(η₂κ) and L = log₂(2/(η₂φ)).

(a) For every T ∈ 𝒫 and every C ⊆ T with |C| ≥ φ·|T|, fewer than κM vertices x ∉ Ex(T) satisfy
    |P(x) ∩ C| > η₂·|C|.

(b) Every x ∉ Ex(T) has |P(x) ∩ T| < η₀·|T|, and |Ex(T)| ≤ (10δ/η₂)·M + ν for every T ∈ 𝒫.

(c) For every x ∈ X, the parts T ∈ 𝒫 with x ∈ Ex(T) have total size at most (10/η₂)·|P(x)|.

(d) For every D ≥ 0, the vertices that lie in parts of size at most |Y|·2^(−ν·L − (ν+1)·D) number at
    most (1 + 64δ/(κη₂³))·2^(−D)·|Y|.

## Proof

Start with the partition {Y} and Mk(Y) = ∅, and repeat the following step as long as (a) fails.

**The step.** Suppose (a) fails for a part T and a set C ⊆ T with |C| ≥ φ|T|. Let 𝒦 be the set of the
vertices x ∉ Ex(T) with |P(x) ∩ C| > η₂|C|; so |𝒦| ≥ κM ≥ 1.

First, |C| ≤ |T|/2. Otherwise every x with |P(x) ∩ C| > η₂|C| has |P(x) ∩ T| > η₂|T|/2 = 4η₀|T| and
lies in Ex(T), so 𝒦 would be empty.

Choose 𝒦₀ ⊆ 𝒦 with |𝒦₀| = ⌈κM⌉ and let B be the bipartite graph of the edges of H′ between 𝒦₀ and C. It
has more than η₂·|C|·|𝒦₀| edges. Delete, as long as possible, a vertex of 𝒦₀ whose current degree is at
most e(B)/(2|𝒦₀|) or a vertex of C whose current degree is at most e(B)/(2|C|). The deleted vertices of
𝒦₀ remove at most e(B)/2 edges, and so do the deleted vertices of C. If every vertex were deleted, the
last one would have degree 0 when it is deleted, and the total would be less than e(B), although all
edges are gone. So a non-empty graph remains, on sets 𝒦″ ⊆ 𝒦₀ and C″ ⊆ C, in which

- every x ∈ 𝒦″ has more than η₂|C|/2 ≥ (η₂/2)·|C″| neighbours in C″;
- every y ∈ C″ has more than η₂|𝒦₀|/2 ≥ η₂κM/2 neighbours in 𝒦″.

In particular |C″| > (η₂/2)·|C| ≥ (η₂φ/2)·|T| and |𝒦″| > η₂κM/2. Replace T by the two parts C″ and
R = T ∖ C″ (R is not empty, because |C″| ≤ |T|/2) and put

Mk(C″) = Mk(T) ∪ 𝒦″,  Mk(R) = Mk(T).

Call C″ the split-off part of the step. Parts are only refined, and both new parts inherit the marks of T.

**Energy.** Let 𝓔(𝒫) = Σ_{T∈𝒫} Σ_x |P(x) ∩ T|²/|T|. Since |P(x) ∩ T|²/|T| ≤ |P(x) ∩ T|, we have
0 ≤ 𝓔(𝒫) ≤ e(H′) ≤ δM·|Y|. When a part T is split into A and B, the contribution of a vertex x changes by

a²/|A| + b²/|B| − (a + b)²/|T| = (|A|·|B|/|T|)·(a/|A| − b/|B|)²,  a = |P(x) ∩ A|, b = |P(x) ∩ B|,

so 𝓔 does not decrease. In a step, take A = C″, B = R and x ∈ 𝒦″. Then a/|C″| > η₂/2. As x ∉ Ex(T), we
have b ≤ |P(x) ∩ T| < η₀|T|, and |R| ≥ |T|/2, so b/|R| < 2η₀ = η₂/4. Hence the step increases 𝓔 by at
least

|𝒦″|·(|C″|·|R|/|T|)·(η₂/4)² ≥ (η₂κM/2)·(|C″|/2)·(η₂²/16) = η₂³·κM·|C″|/64.

So the procedure stops, and if C″_s (s = 1, …, S) are the split-off parts of the steps, then

Σ_s |C″_s| ≤ 64δ|Y|/(κη₂³).   (1)

When the procedure stops, (a) holds.

**A bound for one vertex y.** Suppose y lies in the split-off parts of the steps s₁ < s₂ < … < s_j. The
part T that is split in step s_i contains y, so it is contained in C″_{s_1}, …, C″_{s_(i−1)} and has
inherited their marks: Mk(T) ⊇ 𝒦″_{s_1} ∪ … ∪ 𝒦″_{s_(i−1)}. The set 𝒦″_{s_i} is disjoint from Ex(T), hence
from these earlier sets. In step s_i the vertex y has more than η₂κM/2 neighbours in 𝒦″_{s_i}. So D(y)
contains j pairwise disjoint sets of more than η₂κM/2 elements each, and |D(y)| ≤ δM gives

j < 2δ/(η₂κ) = ν.   (2)

**Proof of (b).** The first statement is the definition of Ex(T). Let T ∈ 𝒫 and y ∈ T. A step contributes
to Mk(T) exactly if its split-off part contains T, that is, contains y. By (2) there are fewer than ν such
steps, and each contributes at most ⌈κM⌉ ≤ κM + 1 marks. So |Mk(T)| ≤ ν·κM + ν = (2δ/η₂)·M + ν. The
number of x with |P(x) ∩ T| ≥ η₀|T| is at most e(X, T)/(η₀|T|) ≤ δM/η₀ = (8δ/η₂)·M.

**Proof of (c).** Fix x. The parts T with |P(x) ∩ T| ≥ η₀|T| have total size at most
|P(x)|/η₀ = (8/η₂)·|P(x)|. If x ∈ Mk(T), then T ⊆ C″_s for a step s with x ∈ 𝒦″_s. Two split-off parts are
nested or disjoint. If C″_{s′} ⊊ C″_s with x ∈ 𝒦″_s, then s′ > s (parts are only refined), the part split
in step s′ lies in C″_s and has x among its marks, so x ∉ 𝒦″_{s′}. Hence the sets C″_s with x ∈ 𝒦″_s are pairwise disjoint. For each of them
|P(x) ∩ C″_s| > (η₂/2)·|C″_s|. So their total size is less than (2/η₂)·|P(x)|.

**Proof of (d).** Call Y and every split-off part C″_s a *source*. Every part that ever occurs is a
source, or it is the remainder R = T ∖ C″ of a part T; in the second case give it the source of T. So the
parts with source A form a decreasing chain A = A₀ ⊋ A₁ ⊋ …, the remainders of A.

Let T ∈ 𝒫 with |T| ≤ |Y|·2^(−νL − (ν+1)D), and follow the parts that contain T from Y down to T.
Passing from a part to its split-off part divides the size by less than 2/(η₂φ) = 2^L, and by (2) this
happens j < ν times on the way. These passages cut the way into j + 1 < ν + 1 stretches; within a stretch
the parts are remainders of one source. The sizes shrink by a factor of at least 2^(νL + (ν+1)D) in
total, so within some stretch they shrink by a factor of at least 2^D. Hence T is contained in a remainder
A_i of some source A with |A_i| ≤ 2^(−D)·|A|. For each source A let A* be the first remainder of A with
|A*| ≤ 2^(−D)|A| (if there is one). Then T ⊆ A_i ⊆ A*. So the vertices in question lie in the union of
the sets A*, which has at most

2^(−D)·Σ_A |A| = 2^(−D)·(|Y| + Σ_s |C″_s|) ≤ (1 + 64δ/(κη₂³))·2^(−D)·|Y|

elements, by (1). ∎

## Remarks

- Only the degrees of the vertices of Y are used, except in (c), which is a statement about one vertex x.
- Remarks of the referee. By (2), Σ_s |C″_s| is the sum over y of the number of steps that split off y, so
  it is less than ν·|Y|. This is smaller than the bound (1), and (d) also holds with 1 + ν in place of
  1 + 64δ/(κη₂³). In (c) the constant 10 can be replaced by 8. Statement (d) only concerns parts smaller
  than |Y|·2^(−24), so it could not be tested numerically in a non-trivial case; the three steps of its
  proof were tested separately.
- (a) and (b) are what Lemma K′ of `KILL_COUNTING.md` needs for the part T, once the vertices of Ex(T) are
  kept away from the places reserved for T. (c) bounds what this costs for a single vertex x. (d) shows
  that almost all vertices lie in parts that are large enough to be unions of cells.
- The Lean proof (`Decomposition.lean`) does not run the procedure and does not use the energy. It proves,
  by induction on |T|, that every set T with inherited marks has a marked partition: if (a) holds for T as
  a single part, T is a part; otherwise the split-off part C″ and the remainder T ∖ C″ are both smaller
  and are treated separately. The bound (2) on the depth, (b), (c) and (d) are carried through the
  induction as properties of the partition of T. In (d) the total size of the split-off parts is bounded
  by ν·|Y| through the depth, as in the referee's remark above, so the Lean statement has the factor
  1 + ν in place of 1 + 64δ/(κη₂³). The Lean statement does not need δ > 0, Y ≠ ∅ or strict inequalities
  in the cleaning step.
