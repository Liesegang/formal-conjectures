# Structured complements: a cell version of the Sauer–Spencer argument

Status: human-style proofs written by an AI on 2026-11-28. A second AI agent refereed Theorem C and
Lemma D (reconstruction of each step, brute-force checks for small m, about 3350 simulated swaps) and
found both correct as stated; its corrections to the surrounding text are included. No human has checked
them. The same swap argument is formalized in Lean for the non-bipartite problem with prefix cells
(`Cells.lean`, `hypercube_isContained_of_cells`); Theorem C itself, in the labelling form below, is not
formalized. The argument is the swap argument of Sauer and Spencer, restricted to bijections that respect
a partition. It covers complements whose edges mostly join cells that are far apart in the cube. It does
not settle Erdős 1035: for a random-like complement of constant density the hypothesis fails for every
choice of cells that are much larger than m/c. (For b = m the cells are single vertices and the
hypothesis is the problem itself.)

## The problem as a labelling problem

Let m = n − 1 and M = 2^m. Let X, Y be sets of size M and H′ ⊆ X × Y. Write P(x) ⊆ Y and D(y) ⊆ X for
the neighbourhoods in H′.

Contract the edges of Qₙ in the last coordinate direction. Every vertex of Q_m then stands for one even
and one odd vertex of Qₙ, and an even vertex is adjacent to the odd vertices at the same place and at
the m neighbouring places. So the bipartite problem (find bijections f : E → X and g : O → Y such that
no edge of Qₙ is mapped into H′) is equivalent to the following.

**(LAB)** Find bijections φ : {0,1}^m → X and ψ : {0,1}^m → Y such that (φ(a), ψ(a′)) ∉ H′ whenever
the Hamming distance of a and a′ is at most 1.

In words: label X and Y by the vertices of Q_m so that every edge of H′ joins labels at distance at
least 2.

## Theorem C

Let 0 ≤ b ≤ m. Let X be partitioned into cells X_q and Y into cells Y_q, where q runs over {0,1}^b and
every cell has 2^(m−b) elements. For q and 1 ≤ j ≤ b let q⊕e_j be q with the j-th bit flipped. Define

- Δ_X(q′ → q) = max over x ∈ X_{q′} of |P(x) ∩ Y_q|,
- Δ_Y(q → q′) = max over y ∈ Y_q of |D(y) ∩ X_{q′}|.

**Theorem C.** Suppose that for every q

(m − b + 1)·[Δ_X(q → q) + Δ_Y(q → q)] + Σ_{j ≤ b} [Δ_X(q⊕e_j → q) + Δ_Y(q → q⊕e_j)] < 2^(m−b).

Then (LAB) has a solution in which φ maps the labels with prefix q onto X_q and ψ maps them onto Y_q.
Hence Qₙ embeds as required.

For b = 0 the condition reads (m + 1)(Δ_X + Δ_Y) < M. This is what the Sauer–Spencer swap argument gives
for the bipartite problem when only ψ is exchanged. For b ≥ 2 there is no condition on the edges of H′
between cells whose indices differ in at least two bits, so the degrees of H′ may be a constant fraction
of M. For b = 1 the degrees may also be a constant fraction of M, because the terms for the neighbouring
cell enter with weight 1 only.

The strict inequality can be replaced by ≤. The label a₀ violates both conditions 1 and 2 of the proof
below, so it is counted twice. The referee checked by exhaustive search for m = 2, b = 1 that the
version with ≤ is sharp.

*Proof.* Call a pair (φ, ψ) admissible if φ and ψ are bijections that map the labels with prefix q onto
X_q and Y_q for every q. A conflict of (φ, ψ) is a pair (a, a′) of labels at distance at most 1 with
(φ(a), ψ(a′)) ∈ H′. Take an admissible pair with the minimum number of conflicts and suppose that there
is a conflict (a, a₀). Let y₀ = ψ(a₀) and let q be the prefix of a₀.

For a label a₁ ≠ a₀ with prefix q, let ψ′ be ψ with the values at a₀ and a₁ exchanged. The pair
(φ, ψ′) is admissible. Conflicts that involve neither a₀ nor a₁ in the second place are unchanged. So if

1. ψ(a₁) ∉ P(φ(a)) for every label a at distance at most 1 from a₀, and
2. φ(a) ∉ D(y₀) for every label a at distance at most 1 from a₁,

then (φ, ψ′) has no conflict with a₀ or a₁ in the second place, while (φ, ψ) had at least one. This
contradicts minimality, so it is enough to find such a₁.

Count the labels a₁ with prefix q that violate 1. The labels at distance at most 1 from a₀ are a₀
itself, m − b labels with prefix q, and one label with prefix q⊕e_j for each j ≤ b. So ψ(a₁) lies in
the union of m − b + 1 sets P(x) ∩ Y_q with x ∈ X_q and of b sets P(x) ∩ Y_q with x ∈ X_{q⊕e_j}. The
number of such a₁ is at most (m − b + 1)·Δ_X(q → q) + Σ_j Δ_X(q⊕e_j → q).

Count the labels a₁ with prefix q that violate 2. Each such a₁ is at distance at most 1 from a label a
with φ(a) ∈ D(y₀). A label a with prefix q has m − b + 1 labels with prefix q within distance 1, a
label with prefix q⊕e_j has exactly one, and all other labels have none. So the number of such a₁ is
at most (m − b + 1)·|D(y₀) ∩ X_q| + Σ_j |D(y₀) ∩ X_{q⊕e_j}|, which is at most
(m − b + 1)·Δ_Y(q → q) + Σ_j Δ_Y(q → q⊕e_j). The label a₀ itself violates 2, because (a, a₀) is a
conflict, so it is included in this count.

By the hypothesis the two counts together are less than 2^(m−b), the number of labels with prefix q.
So some a₁ ≠ a₀ satisfies 1 and 2. ∎

## What Theorem C covers

- Blow-ups. If H′ has no edge between X_q and Y_{q′} whenever q and q′ differ in at most one bit, the
  hypothesis holds trivially. Example: X and Y are each split into k = 2^b parts of equal size and H′
  joins X_i to Y_i completely. Index the parts so that Y_i gets the complement of the index of X_i;
  for b ≥ 2 these indices differ in b ≥ 2 bits.
- The instance of `scripts/slices_example.py`: eight slices, and every y is joined to two slices whose
  indices are not antipodal. Take the slices as the cells X_q and put every y into a cell whose index is
  at distance at least 2 from the indices of both of its slices. A balanced assignment of Y to such cells
  exists for this instance, and then the left side of the hypothesis is 0.
- Theorem C with the slices as cells does not cover the slices example in general. A vertex y whose
  slices have indices that dominate Q_b (every index is within distance 1 of one of them) has no
  admissible cell, and then the hypothesis fails for every assignment. For eight slices this already
  happens for two antipodal slices.

## What it does not cover

For a random-like H′ of constant density c every pair of cells that are much larger than m/c has density
about c. Then the left side of the hypothesis is at least about c(m + 1)·2^(m−b+1), and the hypothesis
fails unless c < 1/(2(m + 1)). Complements that satisfy the hypotheses of `PSEUDORANDOM_CASE.md`
(Theorem P: c ≤ 1/100, conditions (D) and (U), n ≥ n₀(c)) are handled there instead, by a random choice
of φ followed by Hall's theorem for ψ.

The plan followed in this folder is to use both mechanisms at once: cells that keep the structured part
of H′ between far cells, and a random choice inside the cells for the rest. That a proof must have this
form is not proved. The missing statement in this plan is that suitable cells exist for every H′ of
maximum degree at most cM. Two tools for building cells are noted in
`NOTES.md`: sets of labels defined by the number of ones inside a block of coordinates, and subcubes.
Neither is known to suffice in general.

## Lemma D: a decomposition of Y by an energy argument

This lemma is a proved ingredient of the plan in `NOTES.md` (section 追記6). It does not give the
missing statement by itself.

**Lemma D.** Let H′ ⊆ X × Y with |X| = |Y| = M and e(H′) ≤ cM². Let θ > 0 and let m ≥ 1 be any real
number (in the application, m = log₂ M). There is a
partition 𝒫 of Y, obtained from {Y} by successively replacing a part T by two parts C and T ∖ C, such
that

(a) for every T ∈ 𝒫 and every C ⊆ T with 0 < |C| ≤ |T|/4, fewer than θ·(M/m)·ln(|T|/|C|) vertices x
    satisfy both |P(x) ∩ C| > 0.8·|C| and |P(x) ∩ T| < |T|/2;

(b) if (C_s, T_s), s = 1, …, S, are the pairs used in the successive steps (so 0 < |C_s| ≤ |T_s|/4),
    then Σ_s |C_s|·ln(|T_s|/|C_s|) ≤ 15·(c/θ)·m·M.

*Proof.* For a partition 𝒫 of Y put 𝓔(𝒫) = Σ_{T ∈ 𝒫} Σ_x |P(x) ∩ T|²/|T|. Since |P(x) ∩ T| ≤ |T|,
we have 0 ≤ 𝓔(𝒫) ≤ Σ_T Σ_x |P(x) ∩ T| = e(H′) ≤ cM².

Start with 𝒫 = {Y}. While (a) fails for some T ∈ 𝒫 and C ⊆ T, replace T by C and R = T ∖ C. With
a_x = |P(x) ∩ C| and b_x = |P(x) ∩ R|, the identity

a²/|C| + b²/|R| − (a + b)²/|T| = (|C|·|R|/|T|)·(a/|C| − b/|R|)²

shows that 𝓔 does not decrease, and that it increases by Σ_x (|C|·|R|/|T|)·(a_x/|C| − b_x/|R|)².
Let x be one of the vertices counted in (a). Then a_x/|C| > 0.8 and b_x < |T|/2 − 0.8·|C|, hence
b_x/|R| < (|T|/2 − 0.8·|C|)/(|T| − |C|) ≤ 1/2. So x contributes more than 0.09·|C|·|R|/|T| ≥ 0.0675·|C|,
because |R| ≥ (3/4)·|T|. As (a) fails, there are at least θ·(M/m)·ln(|T|/|C|) such x, and the step
increases 𝓔 by more than 0.0675·θ·(M/m)·|C|·ln(|T|/|C|).

Every step strictly refines the partition, so the procedure stops after at most M − 1 steps, and then
(a) holds. The total increase of 𝓔 is at most cM², which gives (b) with the constant 1/0.0675 < 15. ∎

*Consequence for the sizes of the parts.* Let m = log₂ M. For y ∈ Y let T(y) be the part of 𝒫 that
contains y. In a step that replaces T by C and R = T ∖ C, the sum of ln(M/|T(y)|) over all y grows by
|C|·ln(|T|/|C|) + |R|·ln(|T|/|R|). With ρ = |C|/|T| ≤ 1/4 the second term is
|T|·(1 − ρ)·ln(1/(1 − ρ)) ≤ ρ·|T| = |C| ≤ |C|·ln(|T|/|C|)/ln 4. So by (b)

Σ_y ln(M/|T(y)|) ≤ (1 + 1/ln 4)·15·(c/θ)·m·M < 26·(c/θ)·m·M,

and for every δ > 0 all but δM vertices y lie in parts of size at least M^(1 − 37.6·c/(θδ)).

*Heuristic reading of (a); not a proved statement.* Let φ be a uniformly random bijection and suppose
that the vertices x with |P(x) ∩ T| ≥ |T|/2 are kept away from the positions reserved for T. (Such
exclusions change the distribution of φ; this is ignored here.) Fix C ⊆ T with |C| ≤ |T|/4 and put
L = ln(|T|/|C|). By (a), fewer than θ·(M/m)·L of the remaining vertices cover more than 80% of C. So the
probability that a position reserved for T has no such vertex among its m + 1 neighbours is at least
about (1 − θL/m)^(m+1). This is about (|C|/|T|)^θ when θL is much smaller than √m, and it is larger than
|C|/|T| for every C when θ ≤ 0.72. This is a first-moment statement only. Turning it into Hall's
condition for all subsets, and placing the vertices x under the resulting exclusions, are the open steps.

## Lemma D*: the decomposition in the form needed by Lemma K

Status: written on 2026-11-28 after the referee report on Lemma D and Lemma K. **Not refereed.** It is a
variant of Lemma D with other thresholds. `KILL_COUNTING.md` contains Lemma K.

For T ⊆ Y and η₀ > 0 call x a *member* of T if |P(x) ∩ T| ≥ η₀·|T|, and write Mem(T) for the set of
members.

**Lemma D\*.** Let H′ ⊆ X × Y with |X| = |Y| = M and e(H′) ≤ δM². Let 0 < η₂ ≤ 1/4, η₀ = η₂/4, κ > 0
and 0 < φ ≤ 1/2. There is a partition 𝒫 of Y, obtained from {Y} by successively replacing a part T by two
parts C and T ∖ C, such that

(a\*) for every T ∈ 𝒫 and every C ⊆ T with |C| ≥ φ·|T|, fewer than κM vertices x ∉ Mem(T) satisfy
     |P(x) ∩ C| > η₂·|C|;

(b\*) Σ_{y ∈ Y} ln(M/|T(y)|) ≤ 8δ·(ln(1/φ) + 1)·M/(κ·η₂²), where T(y) is the part that contains y.

*Proof.* Use the energy 𝓔(𝒫) = Σ_{T ∈ 𝒫} Σ_x |P(x) ∩ T|²/|T| of the proof of Lemma D; it lies between 0
and e(H′) ≤ δM² and does not decrease under refinement.

Start with 𝒫 = {Y}. Suppose (a\*) fails for T ∈ 𝒫 and C ⊆ T, and let 𝒦 be the set of the vertices x
counted there, so |𝒦| ≥ κM. If |C| > |T|/2, every x with |P(x) ∩ C| > η₂|C| has
|P(x) ∩ T| > η₂|T|/2 = 2η₀|T| and is a member of T; so 𝒦 would be empty. Hence |C| ≤ |T|/2. Replace T
by C and R = T ∖ C. For x ∈ 𝒦 put a_x = |P(x) ∩ C| and b_x = |P(x) ∩ R|. Then a_x/|C| > η₂ and
b_x/|R| < η₀|T|/|R| ≤ 2η₀ = η₂/2, because |R| ≥ |T|/2. By the identity in the proof of Lemma D the step
increases 𝓔 by at least

|𝒦|·(|C|·|R|/|T|)·(η₂/2)² ≥ κM·|C|·η₂²/8.

Every step refines the partition, so the procedure stops, and then (a\*) holds. If (C_s, T_s) are the
pairs used in the steps, the total increase is at most δM², hence Σ_s |C_s| ≤ 8δM/(κη₂²).

In a step with ρ = |C|/|T| ≤ 1/2 the sum Σ_y ln(M/|T(y)|) grows by |C|·ln(|T|/|C|) + |R|·ln(|T|/|R|).
The first term is at most |C|·ln(1/φ). The second is |T|·(1 − ρ)·ln(1/(1 − ρ)) ≤ ρ|T| = |C|. Summing
over the steps gives (b\*). ∎

**Corollary (Lemma D\* with Lemma K).** Let r ≥ 0 be an integer, let η₂ ≤ min(1/4, 1/(2(r + 1))), let
t > 0 and let 𝒫 be the partition of Lemma D\* for φ = e^(−1.39t)/2. Assume every y ∈ Y has
|D(y)| ≤ δM, and t ≥ 2δn. Let T ∈ 𝒫 and let X₀ ⊆ X ∖ Mem(T) with |X₀| ≥ M/2. If x₁, …, xₙ are independent
and uniform in X₀, then

Pr( |T ∖ (P(x₁) ∪ … ∪ P(xₙ))| < (|T|/2)·e^(−1.39t) ) ≤ (2nκ)^(r+1) + (r + 1)·n^r·(2eδn/t)^t.

*Proof.* Apply Lemma K to the set T, the random subset 𝐏 = P(x) ∩ T with x uniform in X₀, η₁ = 1/2,
μ = 2δ and 2κ in place of κ. (S1) holds because Pr(y ∈ 𝐏) = |D(y) ∩ X₀|/|X₀| ≤ δM/(M/2). (S2) holds
because x is not a member of T, and (r + 1)·η₀ ≤ 1/8. For (S3) note that a set C ⊆ T with
|C| ≥ (|T|/2)e^(−1.39t) = φ|T| has fewer than κM vertices x ∉ Mem(T) with |P(x) ∩ C| > η₂|C|, and
η₂ is at most the threshold min(1/4, 1/(2(r + 1))) of Lemma K. ∎

The corollary treats independent vertices that are not members of T. To use it for an embedding one
still has to keep the members of T away from the positions that receive the vertices of T, to pass from
independent vertices to a random bijection, and to verify Hall's condition. These steps are not written.

