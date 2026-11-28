# A spanning hypercube under minimum degree (1 − n^(−9/10))·2ⁿ (Theorem R)

Status: human-style proof written by an AI on 2026-11-28. **The theorem is verified in Lean**
(`PolynomialBound.lean`, `hypercube_isContained_of_rpow_ge`, checked on 2026-11-29). The Lean proof follows
the steps of this document, but it is not a line-by-line formalization of this text: it uses simpler
parameters and other constants, and its n₀ is not explicit and far larger than the 10^351 below (see `README.md` and `NOTES.md`, 追記35 and 36). Three further AI agents checked it on the same day. One
refereed the ingredients Lemma M and Lemma K′. One refereed this file: it reconstructed every step,
compared the two statements quoted from Lu–Székely with the text of the paper, evaluated 51 inequalities
of the proof at n = 10^360, 10^400, 10^600 and 10^1000, and checked Lemma S and Lemma N exhaustively on
small cases; its verdict was "correct after the listed repairs" (seven slips or unclear sentences, no
gap). The third audited the foundations independently: it reconstructed Lemma K, Lemma K′ and Lemma M,
rechecked every hypothesis at the places where they are applied here, and compared the inequality of
Lemma K and K′ with exact probabilities in about 3.5 million cases without finding a violation; it found
no gap and asked for the clarifications that are now included. No human has checked the proof, and a
proof of this length that only AI agents have read can still contain an error. The result is asymptotic:
the proof needs n ≥ n₀ with an astronomically large n₀ (see the last section). It does not settle
Erdős 1035, which asks for a constant c > 0 in place of n^(−9/10).

## Statement

**Theorem R.** There is n₀ such that for every n ≥ n₀ every graph G on 2ⁿ vertices with minimum degree
at least (1 − n^(−9/10))·2ⁿ contains a spanning copy of Qₙ.

For comparison: the Sauer–Spencer theorem gives this with 1/(2n) in place of n^(−9/10)
(`Main.lean`, `erdos_1035_inv_dim`), and `LOG_IMPROVEMENT.md` gives ln n/(80n).

## Reduction

Let m = n − 1 and M = 2^m. Split V(G) into sets X and Y of size M, and let H′ ⊆ X × Y be the set of
pairs that are not edges of G. Write P(x) ⊆ Y and D(y) ⊆ X for the neighbourhoods in H′. Every vertex has
fewer than n^(−9/10)·2ⁿ non-neighbours, so with

δ = 2·n^(−9/10)

we have |P(x)| ≤ δM and |D(y)| ≤ δM for all x and y.

Call the vertices of Q_m *places*. For a place w let N[w] consist of w and its m neighbours in Q_m; so
|N[w]| = n. By the labelling form (LAB) in `STRUCTURED_CASE.md` it is enough to find bijections
f : Q_m → X and g : Q_m → Y with

D(g(w)) ∩ f(N[w]) = ∅ for every place w.   (★)

## Parameters

All logarithms are natural unless a base is written. Let

- μ = 9δ, K = e^15, t = Kμn (so t = 18K·n^(1/10)), κ = n^(−13/10)/3;
- r = ⌈10t/ln n⌉ + 19, η₂ = 1/(2(r + 1)), η₀ = η₂/128, φ = e^(−5.4t)/2, p = 2e^(−3t)·n^(−6);
- η₂′ = η₂/16, φ′ = η₂φ/2, κ′ = η₂κ/132 (the parameters for Lemma M);
- ν = 2δ/(η₂′κ′) = 4224δ/(η₂²κ), L = log₂(2/(η₂′φ′)), Γ = 1 + 64δ/(κ′η₂′³);
- D = ⌈1.45t + 4 + log₂ Γ⌉, σ = Γ·2^(−D), b₁ = ⌈νL + (ν + 1)D⌉, b₂ = ⌈1.45t⌉ + 5, b = b₁ + b₂;
- s = 2^(m−b), ε = 2σ + 3·2^(−b₂), a₀ = ⌈17n/η₂⌉.

Since 2^(−1.45t) ≤ e^(−t), we have σ ≤ e^(−t)/16, 2^(−b₂) ≤ e^(−t)/32 and ε < e^(−t)/4.

The proof uses the following facts. They hold for all large n; this is checked in the last section.

- (F1) t ≥ 100·ln n, δ ≤ 1/100 and r + 1 ≤ n.
- (F2) b ≤ m/2. Hence b + 1 ≤ n, s ≥ 2^(m/2), and s ≥ e^(6t)·n^30; in particular s ≥ 101n.
- (F3) 320·(b + 1)·δ/η₂ ≤ 1/4.

Consequences of (F1), used below without further comment:

- (F4) (1.01nκ)^(r+1) + (r + 1)·n^r·(eμn/t)^t ≤ p. Indeed 1.01nκ ≤ n^(−3/10) and
  (3/10)·(r + 1)·ln n ≥ 3t + 6 ln n, so the first term is at most e^(−3t)n^(−6). In the second term
  eμn/t = e/K = e^(−14) and r·ln n ≤ 10t + 20 ln n, so it is at most n^21·e^(−4t) ≤ e^(−3t)n^(−6).
- (F5) p ≤ e^(−2.78t)/(2352n⁵), p ≤ 1/(16n²) and p ≤ e^(−1.39t)/4.2.
- (F6) 1.01nκ + (e/K)^t ≤ 1/8.
- (F7) ε ≤ η₀, and (r + 3)·η₀ ≤ 1/2 (because η₀ = 1/(256(r + 1))).
- (F8) e^(−t)·(1 + t) ≤ 1/(8192n³) and 1120n³·e^(−1.22t)·(1 + 4t) ≤ 1.

## Step 1: decomposition of Y

Apply Lemma M of `DECOMPOSITION.md` to X, Y, H′ with the parameters η₂′, φ′, κ′ (note η₂′/8 = η₀). Its
hypotheses η₂′ ≤ 1/4, φ′ ≤ 1/2 and κ′M ≥ 1 hold for large n (κ′ is at least a negative power of n). It
gives a partition 𝒫 of Y and sets Ex(T) ⊆ X, T ∈ 𝒫, with:

- (M1) for T ∈ 𝒫 and C ⊆ T with |C| ≥ φ′|T|, fewer than κ′M vertices x ∉ Ex(T) have
  |P(x) ∩ C| > η₂′|C|;
- (M2) every x ∉ Ex(T) has |P(x) ∩ T| < η₀|T|, and |Ex(T)| ≤ (160δ/η₂)·M + ν;
- (M3) for every x, the parts T with x ∈ Ex(T) have total size at most (160δ/η₂)·M;
- (M4) at most σM vertices lie in parts of size at most M·2^(−νL − (ν+1)D).

Call a part *big* if it has more than M·2^(−b₁) = 2^(b₂)·s vertices, and *small* otherwise. By (M4) and
b₁ ≥ νL + (ν + 1)D, the small parts contain at most σM vertices in total.

## Step 2: cells

For q ∈ {0,1}^b let Cell(q) be the set of the places whose first b coordinates are q. A cell has s places.
Two cells are *near* if their indices differ in at most one coordinate; a cell is near b + 1 cells
(itself included). For a place w in Cell(q), the set N[w] has m − b + 1 places in Cell(q) and one place in
each of the b other cells near Cell(q).

**Claim 2.** There are a set T′ ⊆ Y and a set Q(T) ⊆ {0,1}^b for every big part T such that the sets T′
partition Y, the sets Q(T) partition {0,1}^b, and

|T′| = |Q(T)|·s,  |T ∖ T′| ≤ ε|T|,  |T′ ∖ T| ≤ ε|T|.

*Proof.* Let T₁, …, T_k be the big parts and N_i = |T_i| > 2^(b₂)s; so ks < 2^(−b₂)M. Let Y₀ be the union
of the small parts, M₁ = Σ N_i = M − |Y₀| ≥ M/2, k_i⁰ = ⌊N_i/s⌋ and Δ = 2^b − Σ k_i⁰. Then
Δs = |Y₀| + Σ (N_i − k_i⁰s), so 0 ≤ Δs < σM + ks. Choose integers e_i equal to ⌊ΔN_i/M₁⌋ or ⌈ΔN_i/M₁⌉
with Σ e_i = Δ, and put k_i = k_i⁰ + e_i. Then Σ k_i = 2^b and

e_i·s ≤ (ΔN_i/M₁ + 1)·s < N_i·(σM + ks)/M₁ + s ≤ (2σ + 2·2^(−b₂) + 2^(−b₂))·N_i = εN_i.

If e_i = 0, let T_i′ be a subset of T_i of size k_i s; fewer than s ≤ εN_i vertices are removed. If
e_i ≥ 1, then k_i s > N_i, and T_i′ is T_i together with k_i s − N_i ≤ e_i s ≤ εN_i further vertices, taken
from Y₀ and from the removed vertices. The numbers match because Σ k_i s = M. Finally split {0,1}^b into
sets Q(T_i) of sizes k_i. ∎

For a big part T write N = |T|, N′ = |T′|, T° = T ∩ T′, let R(T) be the union of the cells Cell(q),
q ∈ Q(T) (the *region* of T), and let near(T) be the set of the cells that are near a cell of Q(T). So
|R(T)| = N′, |T°| ≥ (1 − ε)N, |T′ ∖ T°| ≤ εN, (1 − ε)N ≤ N′ ≤ (1 + ε)N and |near(T)| ≤ (b + 1)·|Q(T)|.
Put also

m⋆ = (N/2)·e^(−1.39t),  w₀ = ⌈e^(−t)N⌉,  w₁ = ⌈e^(−4t)N⌉,  d⋆ = (N′/2)·e^(−9δn).

Since N > 2^(b₂)s, the numbers m⋆, w₀, w₁ are huge by (F2): for instance e^(−4t)N ≥ 65536·n³·(r + 1)².

## Step 3: pools

For a cell q let Forb(q) be the union of the sets Ex(T) over the big parts T with Cell(q) ∈ near(T).
The b + 1 cells near Cell(q) belong to at most b + 1 regions, so by (M2) and (F3)

|Forb(q)| ≤ (b + 1)·((160δ/η₂)·M + ν) ≤ M/4.

Here (b + 1)(160δ/η₂)·M ≤ M/8 by (F3), and (b + 1)ν ≤ b(b + 1) ≤ M/8, because ν ≤ νL ≤ b₁ ≤ b ≤ m/2 by
(F2).

A vertex x lies in Forb(q) only if Cell(q) ∈ near(T) for a big part T with x ∈ Ex(T). By (M3) the
number of such cells is at most Σ (b + 1)·N′/s ≤ (b + 1)(1 + ε)(160δ/η₂)·2^b ≤ 2^b/4.

(The counting at the end of the next proof is verified in Lean: `Switching.lean`,
`card_matchings_through_edge_mul_le`, applied to the graph 𝒜′.)

**Lemma S (switching).** Let 𝒜 be a bipartite graph with sides U and X of size N₀ in which every vertex
has degree at least (1 − θ)N₀, where θ ≤ 1/4. Let F be a uniformly random perfect matching of 𝒜. Let
e₀, e₁, …, e_k be the edges of a matching of 𝒜, where k ≤ N₀/100 and N₀ ≥ 2000. Then

Pr(e₀ ∈ F | e₁, …, e_k ∈ F) ≤ 2.05/N₀  (if the condition has positive probability).

*Proof.* A perfect matching exists by Hall's theorem. Remove the ends of e₁, …, e_k. The condition turns
F into a uniformly random perfect matching of the remaining graph 𝒜′, which has N₁ = N₀ − k vertices on
each side and minimum degree at least d = (1 − θ)N₀ − k. Let e₀ = ux. For a perfect matching F ∋ e₀ of 𝒜′
call u′ ≠ u *good* if u′x and u·F(u′) are edges. At least d − 1 vertices u′ ≠ u are adjacent to x; their
partners F(u′) are d − 1 distinct vertices other than x; and u has at least d − 1 neighbours other than
x. So at least 2(d − 1) − (N₁ − 1) ≥ (1 − 2θ)N₀ − k − 1 vertices u′ are good. For a good u′, replacing the
edges ux, u′F(u′) by uF(u′), u′x gives a perfect matching without e₀. From the result one recovers F
(the partner of u and the partner of x determine the switch). So the matchings containing e₀ are at most
a fraction 1/((1 − 2θ)N₀ − k − 1) ≤ 1/(0.49N₀ − 1) ≤ 2.05/N₀ of all perfect matchings of 𝒜′. ∎

**Claim 3 (pools).** There is a partition of X into sets X_q, q ∈ {0,1}^b, with |X_q| = s and
X_q ∩ Forb(q) = ∅, such that:

- (P1) |D(y) ∩ X_q| ≤ 8.5δ·(s − n) for every y ∈ Y and every q;
- (P2) for every big part T, every Cell(q) ∈ near(T) and every τ = (x₁, …, x_{a₀}) ∈ X^(a₀) for which
  the set C₀(T, τ) = {y ∈ T : at least (η₂/4)·a₀ indices i have x_i ∈ D(y)} has at least φ′N elements,
  fewer than (η₂/16)·κs vertices x ∈ X_q have |P(x) ∩ C₀(T, τ)| > η₂′·|C₀(T, τ)|.

*Proof.* Let 𝒜 be the bipartite graph between the places and X in which a place of Cell(q) is joined to
the vertices outside Forb(q). By the two bounds above every vertex of 𝒜 has degree at least 3M/4. Let F
be a uniformly random perfect matching of 𝒜 and X_q = F(Cell(q)). By Lemma S and the chain rule, for
distinct places u₁, …, u_j and distinct vertices x₁, …, x_j with j ≤ M/100,

Pr(F(u_i) = x_i for all i) ≤ (2.05/M)^j.

*Pool bound.* Let 𝔅 ⊆ X with |𝔅| ≤ βM, and let z be an integer with 8.2βs ≤ z ≤ M/50. Then
Pr(|𝔅 ∩ X_q| ≥ z) ≤ 2^(−⌊z/2⌋). To see this, let j = ⌊z/2⌋. A fixed j-subset of 𝔅 lies in X_q with
probability at most s^j·(2.05/M)^j. So the expected number of j-subsets of 𝔅 ∩ X_q is at most
C(|𝔅|, j)·(2.05·2^(−b))^j, while |𝔅 ∩ X_q| ≥ z gives at least C(z, j) of them. If |𝔅| < z the event is
impossible. Otherwise C(|𝔅|, j)/C(z, j) ≤ (|𝔅|/(z − j))^j, and the probability is at most
(2.05βs/(z − j))^j ≤ (4.1βs/z)^j ≤ 2^(−j).

In both applications below z ≤ s, and s ≤ M/64 because b ≥ b₂ ≥ 6; so z ≤ M/50 and j ≤ M/100.

For (P1) take 𝔅 = D(y), β = δ and z = ⌈8.2δs⌉. There are M·2^b pairs (y, q), and ⌊z/2⌋ ≥ m + b + 2 by
(F2). If |D(y) ∩ X_q| < z, then |D(y) ∩ X_q| ≤ 8.2δs ≤ 8.5δ(s − n).

For (P2) let 𝔅 be the set of all x ∉ Ex(T) with |P(x) ∩ C₀(T, τ)| > η₂′|C₀(T, τ)|. By (M1), |𝔅| < κ′M.
Take β = κ′ and z = ⌈(η₂/16)κs⌉; then z ≥ 8.2κ′s because 8.2/132 < 1/16. There are at most
2^(2b)·M^(a₀) triples (T, q, τ), and ⌊z/2⌋ ≥ 2b + m·a₀ + 2 by (F2) and a₀ ≤ 34n² + 1 (which holds
because r + 1 ≤ n). If Cell(q) ∈ near(T), then
X_q ∩ Ex(T) = ∅, so the vertices counted in (P2) all lie in 𝔅.

So with probability more than 0 all of (P1) and (P2) hold. ∎

Fix such pools.

**Claim 4.** For every big part T, every Cell(q) ∈ near(T) and every C ⊆ T with |C| ≥ φN, fewer than κs
vertices x ∈ X_q have |P(x) ∩ C| > η₂|C|.

*Proof.* Suppose 𝒜 ⊆ X_q has ⌈κs⌉ = a elements and every x ∈ 𝒜 has |P(x) ∩ C| > η₂|C|. For y ∈ T let
d(y) = |D(y) ∩ 𝒜|/a. The number of edges between 𝒜 and C is more than η₂|C|a, so the set
C⁻ = {y ∈ C : d(y) ≥ η₂/2} has more than (η₂/2)|C| ≥ φ′N elements.

Choose x₁, …, x_{a₀} independently and uniformly from 𝒜 and let τ = (x₁, …, x_{a₀}). For y ∈ T the number
of indices i with x_i ∈ D(y) is binomial with mean a₀·d(y). By Chernoff's inequality it is less than
(η₂/4)a₀ with probability at most exp(−a₀η₂/16) if d(y) ≥ η₂/2, and it is at least (η₂/4)a₀ with
probability at most exp(−a₀η₂/24) if d(y) < η₂/8. As 2M·exp(−a₀η₂/24) < 1, some τ satisfies

C⁻ ⊆ C₀(T, τ) ⊆ {y ∈ T : d(y) ≥ η₂/8}.

Write C₀ = C₀(T, τ). Then |C₀| ≥ φ′N, and the number of edges between 𝒜 and C₀ is at least (η₂/8)·a·|C₀|.
So at least (η₂/16)·a ≥ (η₂/16)·κs vertices x ∈ 𝒜 have |P(x) ∩ C₀| > (η₂/16)·|C₀| = η₂′|C₀|. This
contradicts (P2). ∎

## Step 4: random bijections and the estimates for one place

For every q let f_q be a uniformly random bijection Cell(q) → X_q, independently for different q, and let
f be their union. For a big part T and a place w ∈ R(T) put

C(w) = {y ∈ T′ : D(y) ∩ f(N[w]) = ∅} = T′ ∖ ⋃_{u∈N[w]} P(f(u)).

Let u₁, …, uₙ be the places of N[w]. They lie in cells of near(T). Given the values f(u_j), j ≠ i, and
nothing else about f, the value f(u_i) is uniform on the vertices of its pool that are not among these
values; there are at least s − n of them. (The variables of Lemma K′ below are exactly
f(u₁), …, f(uₙ); the values of f at other places are never conditioned on.) By (P1), (M2) and Claim 4 this gives, for every i and conditionally on every choice of
the values f(u_j), j ≠ i:

- (U1) Pr(y ∈ P(f(u_i))) ≤ 8.5δ ≤ μ for every y ∈ Y;
- (U2) |P(f(u_i)) ∩ T| < η₀N;
- (U3) Pr(|P(f(u_i)) ∩ C| > η₂|C|) ≤ κs/(s − n) ≤ 1.01κ for every C ⊆ T with |C| ≥ φN (C may depend on
  the other values).

Call W₀ ⊆ T° *regular* if |W₀| = w₁ and |P(x) ∩ W₀| ≤ 4η₀w₁ for every x ∉ Ex(T).

**Claim 5.** Let T be a big part and w ∈ R(T).

- (E1) Pr(|C(w) ∩ T°| < m⋆) ≤ p. The same bound holds conditionally on f(u) = x, for every u ∈ N[w] and
  every x in the pool of the cell of u.
- (E2) For every W₀ ⊆ T° with |W₀| = w₀: Pr(C(w) ∩ W₀ = ∅) ≤ 1/8.
- (E3) For every regular W₀: Pr(C(w) ∩ W₀ = ∅) ≤ p.
- (E4) For every y ∈ T′: Pr(y ∈ C(w)) ≥ e^(−9δn).

*Proof.* (E1) Apply Lemma K′ of `KILL_COUNTING.md` to the set T°, the number N, the sets
P_i = P(f(u_i)) ∩ T°, ξ_i = f(u_i), a = 1, and μ, η₀, t, r as above, with 1.01κ in place of κ. Here
|T°| ≥ (1 − ε)N ≥ (1 − η₀)N and (r + 2)η₀ ≤ 1/2 by (F7); (S1′) and (S2) are (U1) and (U2); and (S3′) is
(U3), because m⋆ ≥ φN. The lemma and (F4) give the bound p. For the conditional statement use the remark
after Lemma K′ with the fixed set P(x) ∩ T° (which has fewer than η₀N elements, as x ∉ Ex(T)) and a = 2;
the other n − 1 values still satisfy (U1)–(U3) under the condition.

(E3) Apply Lemma K′ to the set W₀, with w₁ in place of N, a = 0, 4η₀ in place of η₀, and
P_i = P(f(u_i)) ∩ W₀. Here (r + 1)·4η₀ ≤ 1/2; (S2) holds because W₀ is regular and f(u_i) ∉ Ex(T); and
(S3′) follows from (U3), because (w₁/2)e^(−1.39t) ≥ (N/2)e^(−5.39t) ≥ φN. So with probability at least
1 − p at least (w₁/2)e^(−1.39t) > 0 elements of W₀ lie in C(w).

(E2) Let C₀ = W₀, C_j = C_{j−1} ∖ P(f(u_j)) and ℓ_j = |P(f(u_j)) ∩ C_{j−1}|/|C_{j−1}| (0 if C_{j−1} = ∅).
Call step j heavy if |C_{j−1}| ≥ φN and ℓ_j > η₂. By (U3) some step is heavy with probability at most
1.01nκ. By (U1), E[ℓ_j | f(u₁), …, f(u_{j−1})] ≤ μ, so Σ ℓ_j > t with probability at most
(eμn/t)^t = (e/K)^t (the bound of the tail event in Lemma K). If no step is heavy and Σ ℓ_j ≤ t, then by
induction |C_j| ≥ w₀·exp(−1.39·(ℓ₁ + … + ℓ_j)) ≥ w₀e^(−1.39t) ≥ φN for all j: step j is not heavy, so
ℓ_j ≤ η₂ ≤ 1/2, and 1 − ℓ ≥ e^(−1.39ℓ) on [0, 1/2]. Then C(w) ∩ W₀ = Cₙ ≠ ∅. Now use (F6).

(E4) By (U1) each place of N[w], given the earlier ones, gets a vertex of D(y) with probability at most
8.5δ. So Pr(y ∈ C(w)) ≥ (1 − 8.5δ)ⁿ ≥ e^(−9δn), because δ ≤ 1/100. ∎

## Step 5: the bad events

For a big part T and W₀ ⊆ T′ let Z(W₀) be the number of places w ∈ R(T) with C(w) ∩ W₀ = ∅, and for
y ∈ T′ let deg(y) be the number of places w ∈ R(T) with y ∈ C(w). Define the events

- B_w (for w ∈ R(T)): |C(w) ∩ T°| < m⋆;
- G²_T: deg(y) < d⋆ for some y ∈ T′;
- G³_T: Z(W₀) > N′/4 for some W₀ ⊆ T° with |W₀| = w₀;
- G⁴_T: Z(W₀) ≥ m⋆ for some regular W₀;
- G_T = G²_T ∪ G³_T ∪ G⁴_T.

B_w depends only on the values of f on N[w]. G_T depends only on the values of f on the set U(T) of the
places in the cells of near(T); |U(T)| ≤ (b + 1)N′.

**Azuma's inequality for f.** Let F be a function of f that depends only on the values on a union U of
cells, and suppose that exchanging the values of f at two places of the same cell changes F by at most c.
Then Pr(F ≥ E F + λ) and Pr(F ≤ E F − λ) are at most exp(−λ²/(2|U|c²)). (Reveal the values of f on U one
place at a time; the Doob martingale has differences at most c. This is the argument of Step C in
`PSEUDORANDOM_CASE.md`, applied cell by cell.)

Exchanging two values of f changes C(w) for at most 2n places w, so it changes deg(y) and Z(W₀) by at
most 2n. Let

E = N·e^(−2.78t)/(140(b + 1)n²).

By (F2), E ≥ 8·(2b + m + 5).

**Claim 6.** Pr(B_w) ≤ p, Pr(B_w | f(u) = x) ≤ p (for u ∈ N[w]), and Pr(G_T) ≤ exp(−E/2).

*Proof.* The bounds for B_w are (E1).

G²_T: by (E4), E deg(y) ≥ N′e^(−9δn) = 2d⋆. So
Pr(deg(y) < d⋆) ≤ exp(−d⋆²/(8(b + 1)N′n²)) = exp(−N′e^(−18δn)/(32(b + 1)n²)) ≤ exp(−4E),
because 2.78t ≥ 18δn and N′ ≥ (32/35)·N. There are N′ ≤ M vertices y and m ≤ E/8, so Pr(G²_T) ≤ exp(−E)/3.

G³_T: by (E2), E Z(W₀) ≤ N′/8. So Pr(Z(W₀) > N′/4) ≤ exp(−N′/(512(b + 1)n²)). The number of sets W₀ is
at most (eN/w₀)^(w₀) ≤ exp(2e^(−t)(1 + t)N) ≤ exp(N′/(1024(b + 1)n²)) by (F8). So
Pr(G³_T) ≤ exp(−N′/(1024(b + 1)n²)) ≤ exp(−E)/3.

G⁴_T: by (E3) and (F5), E Z(W₀) ≤ N′p ≤ m⋆/2 for a regular W₀. So
Pr(Z(W₀) ≥ m⋆) ≤ exp(−m⋆²/(32(b + 1)N′n²)) ≤ exp(−1.08E). The number of regular sets is at most
(eN/w₁)^(w₁) ≤ exp(2e^(−4t)(1 + 4t)N) ≤ exp(E/4) by (F8). So Pr(G⁴_T) ≤ exp(−0.83E) ≤ exp(−E/2)/3. ∎

## Step 6: the local lemma

A *canonical event* is an event A_π = {f(u) = π(u) for all u in the domain of π}, where π is an injective
map from a set of places to X that maps every place into the pool of its cell. Two canonical events
*conflict* if they give different values to one place or the same value to two different places.

**Lemma N.** Let A be a canonical event and let B₁, …, B_k be canonical events none of which conflicts
with A. Then Pr(A ∩ ¬B₁ ∩ … ∩ ¬B_k) ≤ Pr(A)·Pr(¬B₁ ∩ … ∩ ¬B_k).

*Proof.* For one cell this is Theorem 1 of Lu and Székely (Electron. J. Combin. 14 (2007), R63) for the
uniform space of injections, when no event is the whole space (empty π). If A is the whole space, the
inequality is trivial. If some B_j is the whole space, both sides are 0.
In general use induction on the number of cells. Write the space as Ω₁ × Ω₂, where Ω₂ belongs to one cell
and Ω₁ to the others, and A = A¹ × A², B_j = B_j¹ × B_j². Conflicts happen inside a cell, so A^i and B_j^i
do not conflict. For ω₂ ∈ Ω₂ let J(ω₂) = {j : ω₂ ∈ B_j²}, and for ω₁ ∈ Ω₁ let J′(ω₁) = {j : ω₁ ∈ B_j¹}.
A point (ω₁, ω₂) avoids all B_j exactly if ω₁ avoids B_j¹ for all j ∈ J(ω₂), and exactly if ω₂ avoids
B_j² for all j ∈ J′(ω₁). Hence, using the statement for Ω₁ and then for Ω₂,

Pr(A ∩ ⋂ ¬B_j) = ∫_{A²} Pr₁(A¹ ∩ ⋂_{j∈J(ω₂)} ¬B_j¹) dω₂ ≤ Pr₁(A¹)·∫_{A²} Pr₁(⋂_{j∈J(ω₂)} ¬B_j¹) dω₂
 = Pr₁(A¹)·∫ Pr₂(A² ∩ ⋂_{j∈J′(ω₁)} ¬B_j²) dω₁ ≤ Pr₁(A¹)·Pr₂(A²)·∫ Pr₂(⋂_{j∈J′(ω₁)} ¬B_j²) dω₁,

and the last integral is Pr(⋂ ¬B_j). ∎

So the conflict graph is a negative dependency graph, and the lopsided local lemma (Erdős–Spencer;
Lemma 3 of Lu–Székely) applies: if every event A of a finite family of canonical events has a weight
x_A ∈ [0, 1) with Pr(A) ≤ x_A·∏ (1 − x_{A′}), the product over the events A′ of the family that conflict
with A, then with positive probability no event of the family occurs.

The family. B_w is the disjoint union of canonical events with domain N[w], and G_T is the disjoint union
of canonical events with domain U(T). Take all these events (an event that belongs to two bad events is
taken twice). Weights: x_A = 2·Pr(A) for A ⊆ B_w, and x_A = e^(Θ_T)·Pr(A) for A ⊆ G_T, where
Θ_T = 4p(b + 1)²N′ + 1/2. Let x_max = 2^(−b)/(4(b + 1)²).

The sum of the weights of the events in G_T is e^(Θ_T)·Pr(G_T) ≤ x_max. Indeed 4p(b + 1)²N′ ≤ E/4 by (F5)
and b + 1 ≤ n, and ln(1/x_max) + 1/2 ≤ 2b + 3 ≤ E/8, while Pr(G_T) ≤ exp(−E/2) by Claim 6.

*An event A ⊆ B_w.* Let w lie in Cell(q). The events that conflict with A are of three kinds.
(i) Events in B_{w′} with N[w′] ∩ N[w] ≠ ∅. There are at most n² such places w′, and the weights sum to
at most 2n²p. (ii) Events in B_{w′} that give a value x of A to another place u′. For each of the n values
x, the place u′ lies in the cell of the pool of x, and w′ is one of n places; the weights sum to
2·Pr(B_{w′} and f(u′) = x) ≤ 2p/s by Claim 6. In total at most n·s·n·2p/s = 2n²p. (iii) Events in G_{T″}
for a part T″ such that near(T″) contains one of the b + 1 cells that meet N[w]. Each cell lies in
near(T″) for at most b + 1 parts, so the weights sum to at most (b + 1)²·x_max ≤ 1/8. Altogether the sum
is at most 4n²p + 1/8 ≤ 1/2 by (F5), the product is at least 1/2, and Pr(A) = x_A/2 is small enough.

*An event A ⊆ G_T.* (i) Events in B_{w′} conflict with A only if N[w′] meets a cell of near(T). Such w′
lie in cells at distance at most 2 from Q(T), at most (b + 1)²·|Q(T)| cells with (b + 1)²N′ places. The
weights sum to at most 2p(b + 1)²N′. (ii) Events in G_{T″} conflict with A only if near(T″) meets near(T).
There are at most 2^b parts in all (T itself included), so the weights sum to at most 2^b·x_max ≤ 1/4.
All weights are at most 1/2,
and 1 − x ≥ e^(−2x) on [0, 1/2], so the product is at least exp(−4p(b + 1)²N′ − 1/2) = e^(−Θ_T), and
Pr(A) = x_A·e^(−Θ_T) is small enough.

Hence there is f such that no event B_w and no event G_T occurs. Fix it.

## Step 7: Hall's condition in every region

**Claim 7.** Let T be a big part. Every W ⊆ T° with |W| ≥ N′/3 contains a regular set.

*Proof.* Let x ∉ Ex(T). By (M2), |P(x) ∩ W| < η₀N ≤ 3.2η₀|W|. For a uniformly random w₁-subset W₀ of W,
Hoeffding's inequality gives Pr(|P(x) ∩ W₀| > 4η₀w₁) ≤ exp(−2·(0.8η₀)²·w₁) < 1/M, because
η₀²w₁ ≥ m. So some W₀ works for all x. ∎

(The deduction in the next lemma is verified in Lean: `Hall.lean`,
`exists_matching_of_four_conditions`.)

**Lemma H.** Let T be a big part. The bipartite graph Λ_T between R(T) and T′ with w ~ y iff y ∈ C(w) has
a perfect matching.

*Proof.* We have: (H1) every place has at least m⋆ neighbours in T° (no B_w); (H2) every y ∈ T′ has at
least d⋆ neighbours; (H3) Z(W₀) ≤ N′/4 for every W₀ ⊆ T° of size w₀; (H4) Z(W₀) < m⋆ for every regular
W₀ (no G_T). Also |T′ ∖ T°| ≤ εN ≤ w₀, and 2w₀ ≤ 4e^(−t)N ≤ d⋆ because t ≥ 9δn + 3.

Suppose Hall's condition fails: some non-empty S ⊆ R(T) has fewer than |S| neighbours. Let W be the set
of the vertices of T′ without a neighbour in S; then |W| > N′ − |S|. By (H1), |S| > m⋆. The set W is not
empty. A vertex of W has at least d⋆ neighbours, all outside S, so |S| ≤ N′ − d⋆ and |W| > d⋆ ≥ 2w₀.
Hence |W ∩ T°| > w₀.

If |W ∩ T°| ≥ N′/3, then by Claim 7 there is a regular W₀ ⊆ W. Every place of S has C(w) ∩ W₀ = ∅, so
|S| ≤ Z(W₀) < m⋆, a contradiction. If |W ∩ T°| < N′/3, then |W| < N′/3 + w₀ ≤ N′/2 and |S| > N′/2. Take
W₀ ⊆ W ∩ T° of size w₀. Then |S| ≤ Z(W₀) ≤ N′/4, a contradiction. ∎

**End of the proof.** The regions R(T) partition Q_m and the sets T′ partition Y. Let g be the union of
the perfect matchings of Lemma H, read as a bijection Q_m → Y. Then g(w) ∈ C(w) for every place w, which
is (★). ∎

## Check of the facts (F1)–(F3)

Let n → ∞. Then t = 18K·n^(1/10), so t ≥ 100 ln n, and δ → 0. Further r + 1 ≤ 10t/ln n + 21 ≤ 11t/ln n,
which is less than n. This is (F1).

1/η₂ = 2(r + 1) ≤ 22t/ln n. So

ν = 4224·δ/(η₂²κ) = 25344·n^(4/10)/η₂² ≤ 1.3·10⁷·n^(4/10)·t²/ln² n.

L = log₂(128·e^(5.4t)/η₂²) ≤ 8t, and Γ is at most a fixed power of n, so log₂ Γ ≤ t/5 and D ≤ 2t. Hence
b₁ ≤ 11νt and b ≤ 12νt ≤ C₁·n^(7/10)/ln² n with a constant C₁. This is o(n), which gives (F2); the
second part of (F2) holds because t = o(n).

Finally 320(b + 1)δ/η₂ ≤ C₂·n^(7/10)·n^(−9/10)·n^(1/10)/ln³ n = C₂·n^(−1/10)/ln³ n → 0, which is (F3).

The constants are huge, so n₀ is astronomically large. With the exact parameters the left side of (F3)
is about 1.44·10⁴³·n^(−1/10)/ln³ n (computed by the third referee; the crude bounds above give a constant
about twice as large). So (F3), the binding condition, first holds near n = 10^350.4, while (F1) holds
from about 10^8 and (F2) from about 10^90. The referees evaluated all side conditions of the proof at
sample values from 10^350.4 to 10^1000; they did not prove monotonicity between the samples, which the
scaling argument above supplies. So n₀ is about 10^351. No attempt was made to reduce it.

Notation. Some letters are used twice: D is the parameter of Lemma M and D(y) is a neighbourhood; N is
|T| and also occurs in N[w], N₀, N′; 𝒜 is the auxiliary graph in Lemma S and Claim 3 and a set of
vertices in Claim 4; E is the quantity of Step 5 and also the expectation; K = e^15 is not related to
Lemma K.

## Remarks

- The exponent 9/10 is not optimized. With κ = n^(−1−a)/3 the quantity in (F3) is of order δ⁶·n^(5+a) up
  to logarithms, so the author expects that the same proof works with n^(−α) for every fixed α > 5/6 (a
  small, K large in terms of a). This variant was not written out or checked.
- Why the method does not reach a constant c. The vertices of Ex(T) are forbidden near the region of T,
  and a pool must avoid Ex(T) for up to b + 1 parts. This needs (b + 1)·δ/η₂ ≤ 1/4, while b must be at
  least the depth ν·L of the decomposition, and η₂ must be about 1/(δn). For constant δ all three fail:
  every vertex x has density above η₀ in a positive proportion of the parts.
- The proof uses only one side of the structure: the decomposition is a decomposition of Y, and X is
  distributed at random subject to the forbidden sets.
