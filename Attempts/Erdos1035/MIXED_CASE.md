# Cells and a codegree condition: constant density near, anything far (Theorem T)

Status: human-style proof written by an AI on 2026-11-28. **Not formalized in Lean.** A second AI agent
refereed it (every step reconstructed; the formulas of Step 1 checked by exact enumeration on small
instances; all inequalities evaluated for m up to 9000) and found the theorem and its proof correct as
written. Its corrections to two remarks and to the wording are included. No human has checked it. The
theorem combines the two cases treated so far: a structure given by cells
(`STRUCTURED_CASE.md`, Theorem C) and a pseudo-random part of constant density (`PSEUDORANDOM_CASE.md`,
Theorem S). It assumes that the cells are given. It does not settle Erdős 1035: no method is known here
that produces such cells for an arbitrary complement (`NOTES.md`, 追記18).

## Setting

Let m ≥ 1, n = m + 1, M = 2^m, let b be an integer with 0 ≤ b ≤ m/2, and s = 2^(m−b). The *places* are the vertices of Q_m, and N[w]
is the set consisting of a place w and its m neighbours. For q ∈ {0,1}^b let Cell(q) be the set of the
places whose first b coordinates are q. Two indices are *near* if they differ in at most one coordinate.

Let X and Y be sets of size M, partitioned into blocks X_q and Y_q (q ∈ {0,1}^b) of size s, and let
H′ ⊆ X × Y, with neighbourhoods P(x) ⊆ Y and D(y) ⊆ X. For y, y′ ∈ Y and an index r let

ε_r(y, y′) = |D(y) ∩ D(y′) ∩ X_r|/s − |D(y) ∩ X_r|·|D(y′) ∩ X_r|/s²,  ε_r⁺ = max(ε_r, 0),

and for y, y′ ∈ Y_q let

E_q(y, y′) = (m − b + 1)·ε_q⁺(y, y′) + Σ_{j≤b} ε⁺_{q⊕e_j}(y, y′).

Let 0 < c ≤ 1/100, γ = 6c and η = 40c. Assume

- (D_c) for all near indices q, r: every y ∈ Y_q has at most cs neighbours in X_r, and every x ∈ X_r has
  at most cs neighbours in Y_q;
- (E_c) for every q, the sum of exp(1.05·E_q(y, y′)) − 1 over all ordered pairs (y, y′) ∈ Y_q × Y_q is at
  most s^(2−η).

Nothing is assumed about the pairs between X_r and Y_q when q and r are not near. They may all belong to
H′.

## Statement

**Theorem T.** There is m₀(c) such that for m ≥ m₀(c) and every b with 0 ≤ b ≤ m/2 the following holds.
Under (D_c) and (E_c) there are
bijections f : Q_m → X and g : Q_m → Y with f(Cell(q)) = X_q and g(Cell(q)) = Y_q for all q, such that
no vertex of f(N[w]) is adjacent in H′ to g(w), for every place w.

By the labelling form (LAB) in `STRUCTURED_CASE.md`, such f and g give a spanning copy of Q_{m+1} in the
graph whose non-edges between X and Y are the pairs of H′.

Remarks.

- For b = 0 there is one cell, and the theorem follows from Theorem S (its hypothesis is then stronger
  than (E)).
- A blow-up with random near pairs satisfies the hypotheses: take any graph F on the index set whose
  edges join indices that are not near, put all pairs between X_r and Y_q into H′ when rq ∈ F, and put a
  random bipartite graph of a fixed density below c between X_r and Y_q when q and r are near. Then (D_c)
  and (E_c) hold with high probability: for y ≠ y′ every ε_r is at most s^(−1/2+o(1)), and the pairs
  y = y′ contribute at most s·s^(3.1c).
- Theorem C needs the near pairs to have density below 1/(2n). Theorem T allows density c, at the price
  of (E_c).
- The referee computed m₀(1/100) = 5041, m₀(1/200) = 11 023 and m₀(1/1000) ≈ 65 860; the binding
  condition is z₀ < s^(1−γ) in Step 4.

## Proof

For every q let f_q be a uniformly random bijection Cell(q) → X_q, independently for different q, and let
f be their union. For a place w ∈ Cell(q) let C(w) = {y ∈ Y_q : D(y) ∩ f(N[w]) = ∅}. The set N[w] has
m − b + 1 places in Cell(q) and one place in each Cell(q ⊕ e_j), j ≤ b. We look for a perfect matching
between Cell(q) and Y_q in the graph w ~ y iff y ∈ C(w), for every q.

**Step 1 (one place).** Fix q and w ∈ Cell(q). Write d_r(y) = |D(y) ∩ X_r|. For y ∈ Y_q

σ(y) := P(y ∈ C(w)) = ∏_{0 ≤ i ≤ m−b} (1 − d_q(y)/(s − i)) · ∏_{j≤b} (1 − d_{q⊕e_j}(y)/s),

and σ(y, y′) := P(y, y′ ∈ C(w)) is the same product with |(D(y) ∪ D(y′)) ∩ X_r| in place of d_r(y).

*Claim 1.* For large m, σ(y, y′) ≤ σ(y)·σ(y′)·exp(1.05·E_q(y, y′)). The quotient is a product of n factors,
one for every place of N[w]. A factor that belongs to a place of Cell(q) is treated as in Claim 1 of
Theorem S, with s in place of M and m − b + 1 in place of n (note m − b + 1 ≤ s/300 for large m): it is at
most exp(1.05·ε_q⁺(y, y′)). The factor of the place in Cell(r), r = q ⊕ e_j, is
1 + ε_r(y, y′)/((1 − a)(1 − a′)) with a = d_r(y)/s ≤ c and a′ = d_r(y′)/s ≤ c, which is at most
exp(1.05·ε_r⁺(y, y′)).

*Claim 2.* σ(y) ≥ (1 − 1.01c)ⁿ ≥ 2s^(−γ/2) for large m. Indeed (1 − 1.01c)ⁿ ≥ 2^(−1.47cn), and
s^(−γ/2) = 2^(−3c(m−b)) ≤ 2^(−1.5cm), because b ≤ m/2.

For a non-empty T₀ ⊆ Y_q let Φ(T₀) be the sum of 1/σ(y) over y ∈ C(w) ∩ T₀, divided by |T₀|. As in
Theorem S, E Φ(T₀) = 1 and, by Claim 1 and (E_c), Var Φ(T₀) ≤ (s/|T₀|)²·s^(−η). Hence

P( C(w) ∩ T₀ = ∅ ) ≤ (s/|T₀|)²·s^(−η),   (1)
P( |C(w)| < s^(1−γ) ) ≤ P( Φ(Y_q) < 1/2 ) ≤ 4s^(−η).   (2)

For (2): if Φ(Y_q) ≥ 1/2, then |C(w)| ≥ (s/2)·min σ(y) ≥ s^(1−γ/2).

*Conditional bound.* Let u ∈ N[w], let r be the index of the cell of u and x ∈ X_r. Condition on
f(u) = x. A vertex y ∈ P(x) is not in C(w). For y ∈ Y_q ∖ P(x) the conditional probability σ′(y) of
y ∈ C(w) is σ(y) divided by one of its factors, so σ′(y) ≥ σ(y); and the quotient
σ′(y, y′)/(σ′(y)σ′(y′)) is the product of the remaining n − 1 factors of Claim 1 (if u ∈ Cell(q), the
factors with i ≥ 1; otherwise all factors except the one of Cell(r)). So it is at most
exp(1.05·E_q(y, y′)). Let Φ′ be the sum of 1/σ′(y) over y ∈ C(w), divided by s. By (D_c),
E Φ′ = |Y_q ∖ P(x)|/s ≥ 1 − c, and Var Φ′ ≤ s^(−η). Hence

P( |C(w)| < s^(1−γ) | f(u) = x ) ≤ s^(−η)/(1/2 − c)² ≤ 5s^(−η).   (3)

**Step 2 (events for one cell).** Let p = 5s^(−η), t₀ = ⌈s^(1−2.5γ)⌉ and
z₀ = s^(1+5γ−η) + n²·(b + 1)^(1/2)·s^(1−1.2γ). For y ∈ Y_q let deg(y) be the number of places w ∈ Cell(q)
with y ∈ C(w), and for T₀ ⊆ Y_q let Z(T₀) be the number of places w ∈ Cell(q) with C(w) ∩ T₀ = ∅. Define

- B_w: |C(w)| < s^(1−γ);
- G_q: deg(y) < s^(1−γ/2) for some y ∈ Y_q, or Z(T₀) > z₀ for some T₀ ⊆ Y_q with |T₀| = t₀.

B_w depends on the values of f on N[w]. G_q depends on the values of f on the (b + 1)·s places of the cells
near Cell(q). Exchanging two values of f inside a cell changes deg(y) and Z(T₀) by at most 2n.
By Azuma's inequality for f (`POLYNOMIAL_BOUND.md`, Step 5):

- E deg(y) ≥ s·min σ(y) ≥ 2s^(1−γ/2), so P(deg(y) < s^(1−γ/2)) ≤ exp(−s^(1−γ)/(8(b + 1)n²));
- E Z(T₀) ≤ s^(1+5γ−η) by (1), so P(Z(T₀) > z₀) ≤ exp(−n²·s^(1−2.4γ)/8), and there are at most
  exp(n·t₀) sets T₀.

Since 1 − 2.4γ > 1 − 2.5γ and 1 − γ > 1 − 2.4γ (the second for the union over the s vertices y), for
large m

P(G_q) ≤ exp(−n²·s^(1−2.4γ)/16).   (4)

**Step 3 (local lemma).** Use the canonical events, Lemma N and the lopsided local lemma exactly as in
Step 6 of `POLYNOMIAL_BOUND.md`, with the parts replaced by the single cells (so N′ = s and
x_max = 2^(−b)/(4(b + 1)²)). The weights are 2·P(A) for the canonical events in B_w and e^Θ·P(A) for those
in G_q, where Θ = 4p(b + 1)²·s + 1/2.

- An event in B_w: the conflicting weights sum to at most 2n²·4s^(−η) + 2n²·5s^(−η) + (b + 1)²·x_max, by (2)
  and (3). Here (b + 1)²·x_max = 2^(−b)/4 ≤ 1/4, and the other terms are below 1/4 for large m. So the
  sum is at most 1/2.
- An event in G_q: the conflicting weights sum to at most 2p(b + 1)²·s + 1/4, so the product is at least
  e^(−Θ).
- e^Θ·P(G_q) ≤ x_max: by (4) this needs n²·s^(1−2.4γ)/16 ≥ 20(b + 1)²·s^(1−η) + 2b + 3, which holds for
  large m because η > 2.4γ and b ≤ m.

So there is f such that no B_w and no G_q occurs.

**Step 4 (Hall).** Fix q. Then (a) |C(w)| ≥ s^(1−γ) for all w ∈ Cell(q); (b) deg(y) ≥ s^(1−γ/2) for all
y ∈ Y_q; (c) Z(T₀) ≤ z₀ for all T₀ ⊆ Y_q of size t₀. Moreover z₀ < s^(1−γ) for large m: the first
term of z₀ is s^(1−γ)·s^(−4c), because η − 5γ = 10c, and the second is s^(1−γ)·n²(b + 1)^(1/2)·s^(−0.2γ),
where s^(0.2γ) ≥ 2^(0.6cm). Also t₀ ≤ s^(1−γ/2). Step E of Theorem P, with s in place of M, gives a perfect matching
g_q between Cell(q) and Y_q. Let g be the union of the g_q. ∎

## What the theorem does not do

The cells and the blocks are part of the hypothesis. For an arbitrary complement of constant density no
way to find them is known here. In the tree example of `NOTES.md` (追記18) the blocks of Y can be taken to
be the leaves, but the blocks of X would have to be chosen inside sets of allowed vertices whose proportion
is a negative power of M. Whether that is possible is a matching problem in a sparse bipartite graph; it
was not checked.
