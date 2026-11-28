# A spanning hypercube under minimum degree (1 − c₀·log n / n)·2ⁿ

Status: human-style proof written by an AI on 2026-11-28. **Not formalized in Lean, except Step 6**
(`Hall.lean`, `exists_matching_of_second_moment`; Steps 2 to 5, the probabilistic part, are not). A second AI
agent refereed it line by line (recomputing every formula and testing the inequalities numerically) and
found no error; no human has checked it. It does not settle Erdős 1035 (that needs a constant in place
of log n / n).

## Statement

**Theorem L.** There is n₀ such that for all n ≥ n₀: if G is a graph on N = 2ⁿ vertices whose
complement H has maximum degree Δ(H) ≤ (ln n / (80 n))·N, then G contains a spanning copy of Qₙ.

In particular, minimum degree ≥ (1 − ln n/(80n))·2ⁿ forces Qₙ. The Sauer–Spencer bound gives this with
1/(2n) in place of ln n/(80n), so with the constant 1/80 the theorem is stronger only when ln n > 40,
that is for n > e⁴⁰ ≈ 2.4·10¹⁷. It is an asymptotic improvement; no attempt was made to optimise the constant.
As written, every inequality below holds for n ≥ 154 055.

Notation: M = N/2, δ = ln n/(40n), L = δn = (ln n)/40, so Δ(H) ≤ δM and e^L = n^(1/40).
E and O are the even and odd vertices of Qₙ. All statements are for n large. The letter P is used both
for probabilities and for the sets P(x) defined below; the meaning is clear from the argument.

## Step 1. Bipartite form

Fix any partition V(G) = X ⊔ Y with |X| = |Y| = M. For x ∈ X put P(x) = N_H(x) ∩ Y, for y ∈ Y put
D(y) = N_H(y) ∩ X; all these sets have size ≤ δM. It suffices to find bijections f : E → X and
g : O → Y such that f(u)g(w) ∉ E(H) for every edge uw of Qₙ.

For a bijection f and w ∈ O let C(w) = {y ∈ Y : D(y) ∩ f(N(w)) = ∅} (the vertices that may be placed
at w). A valid g is exactly a perfect matching of the bipartite graph Λ on O ∪ Y with w ~ y iff y ∈ C(w).

## Step 2. Blocks

Let b = ⌈3·log₂ n⌉, m = 2^b ∈ [n³, 2n³), a = n − 1 − b. For p ∈ {0,1}^a let E_p, O_p be the even and
odd vertices whose first a coordinates equal p; |E_p| = |O_p| = m. A vertex w ∈ O_p has b + 1
neighbours in E_p and exactly one neighbour in E_q for each of the a blocks q at Hamming distance 1
from p. Write N[p] for p together with these a blocks. For large n we have 7(b+1) ≤ n and
a + (b+1)² ≤ 2n (the latter from n ≥ 930); both are used below.

**Claim 2.** There is a partition X = ⊔_p X_p into sets of size m with |D(y) ∩ X_q| ≤ 2δm for all y, q.

*Proof.* Take a uniformly random such partition. |D(y) ∩ X_q| is hypergeometric with mean ≤ δm. The
Chernoff bound holds for hypergeometric variables (Hoeffding's comparison with the binomial case) and
may be applied with the upper bound δm in place of the mean, so the variable exceeds 2δm with
probability ≤ exp(−δm/3) ≤ exp(−n² ln n/120). There are fewer
than 4ⁿ pairs (y, q). ∎

Fix such a partition. Let f_q : E_q → X_q be independent uniformly random bijections and f their union.
Write π_w(y) = P(y ∈ C(w)) and ξ_w(y) = 1[y ∈ C(w)] − π_w(y).

## Step 3. Estimates for one vertex

**Claim 3.1.** π_w(y) ≥ e^(−4L) for all w, y.

*Proof.* Let w ∈ O_p and k_q = |D(y) ∩ X_q| ≤ 2δm. The blocks are independent. An adjacent block q
contributes the factor 1 − k_q/m ≥ 1 − 2δ. The own block contributes
∏_{i=0}^{b} (m − k_p − i)/(m − i) ≥ (1 − 2δm/(m − b))^(b+1) ≥ (1 − 3δ)^(b+1). Hence
π_w(y) ≥ (1 − 3δ)ⁿ ≥ e^(−4δn). ∎

**Claim 3.2.** For y ≠ y′ and w ∈ O_p, with s_q = |D(y) ∩ D(y′) ∩ X_q| and n_q the number of
neighbours of w in E_q,

|P(y, y′ ∈ C(w)) − π_w(y)π_w(y′)| ≤ π_w(y)π_w(y′)·( 3e^(6L)·Σ_{q∈N[p]} n_q s_q/m + 6L²/n ).

*Proof.* Let R be the ratio P(y, y′ ∈ C(w)) / (π_w(y)π_w(y′)); it is a product over the blocks of N[p].
Write k = |D(y) ∩ X_q|, k′ = |D(y′) ∩ X_q| (both ≤ 2δm).

- Adjacent block: the factor is 1 + (s_q/m − kk′/m²)/((1 − k/m)(1 − k′/m)), which lies in
  [1 − 5δ², 1 + 2s_q/m].
- Own block: the factor is ∏_{i=0}^{b} (1 + ((m−i)s_p − kk′)/((m−k−i)(m−k′−i))), and each of the b + 1
  terms lies in [1 − 12δ², 1 + 3s_p/m].

Hence R ≤ exp(3Σ_q n_q s_q/m) ≤ 1 + 3e^(6L)·Σ_q n_q s_q/m, using e^t − 1 ≤ t·e^t and
3Σ_q n_q s_q/m ≤ 6δn = 6L. Also R ≥ 1 − 5aδ² − 12(b+1)δ² ≥ 1 − 6nδ² = 1 − 6L²/n. ∎

**Claim 3.3.** Let B_w be the event |C(w)| < e^(−4L)M/2. Then P(B_w) ≤ π₀ := exp(−n·e^(−8L)/(4L²)).

*Proof.* E|C(w)| ≥ e^(−4L)M by Claim 3.1. |C(w)| is a function of the a + 1 independent variables
f_q, q ∈ N[p]. Changing f_q for an adjacent block changes one image, hence |C(w)| by at most δM;
changing f_p changes it by at most (b+1)δM. McDiarmid's inequality with
Σ c_i² ≤ (a + (b+1)²)δ²M² ≤ 2nδ²M² gives P(B_w) ≤ exp(−2(e^(−4L)M/2)²/(2nδ²M²)). ∎

With L = (ln n)/40 this is π₀ = exp(−400·n^(4/5)/ln² n).

## Step 4. All odd vertices at once (local lemma)

B_w is determined by (f_q)_{q∈N[p]}, so it is mutually independent of all B_{w′} whose block is at
distance ≥ 3 from p. At most d := 2n⁵ vertices w′ lie in blocks at distance ≤ 2. Since 4π₀d ≤ 1, the
asymmetric local lemma with x_w = 2π₀ applies (π₀ ≤ 2π₀(1 − 2π₀)^d) and gives

P(no B_w occurs) ≥ (1 − 2π₀)^M ≥ exp(−4π₀M).   (1)

## Step 5. Two global properties

**Claim 5.1.** Let A_y be the event deg_Λ(y) < e^(−4L)M/2. Then P(A_y) ≤ exp(−e^(−8L)M/(8n⁵)).

*Proof.* E deg_Λ(y) = Σ_w π_w(y) ≥ e^(−4L)M. deg_Λ(y) is a function of the M/m independent variables
f_q, and changing one f_q affects only the at most (a+1)m ≤ 2n⁴ vertices w in blocks of N[q].
McDiarmid gives exp(−2(e^(−4L)M/2)²·m/(M·4n⁸)). ∎

**Claim 5.2.** Let 𝒢 = Σ_{y≠y′} |Σ_w ξ_w(y)ξ_w(y′)| and ε = e^(−20L)/16 = n^(−1/2)/16. Then
P(𝒢 > εM³) ≤ exp(−ε²M/(32n⁵)).

*Proof.* Write G(y,y′) = Σ_w ξ_w(y)ξ_w(y′). By Claim 3.2,
|E G(y,y′)| ≤ Σ_w (3e^(6L)Σ_{q∈N[p(w)]} n_q s_q/m + 6L²/n). Each block q is the own block of m vertices
w (weight b+1) and an adjacent block of a·m vertices (weight 1), so the first part sums to
3e^(6L)·n·|D(y) ∩ D(y′)|. Since Σ_{y≠y′} |D(y) ∩ D(y′)| ≤ Σ_x |P(x)|² ≤ M(δM)²,

Σ_{y≠y′} |E G(y,y′)| ≤ 3e^(6L)L²M³/n + 6L²M³/n.

The terms ξ_w(y)ξ_w(y′) and ξ_{w′}(y)ξ_{w′}(y′) are independent unless w′ is one of the ≤ d + 1 vertices
near w, so Var G(y,y′) ≤ M(d+1) and Σ_{y≠y′} E|G − EG| ≤ M²·(M(d+1))^(1/2). Altogether
E𝒢 ≤ 4e^(6L)L²M³/n ≤ εM³/2. The first inequality absorbs the term 6L²M³/n and the variance term into
e^(6L)L²M³/n, which needs e^(6L) = n^(0.15) ≥ 6 plus a negligible amount, that is n ≥ 154 055 (this is
the binding size condition of the whole proof). The second holds because
e^(26L)L² = n^(0.65)·ln²n/1600 ≤ n/128.
Changing one f_q changes 𝒢 by at most 2n⁴·2M², so McDiarmid gives
P(𝒢 ≥ E𝒢 + εM³/2) ≤ exp(−2(εM³/2)²·m/(M·16n⁸M⁴)) ≤ exp(−ε²M/(32n⁵)). ∎

By (1) and Claims 5.1, 5.2, the probability that no B_w, no A_y occurs and 𝒢 ≤ εM³ is at least

exp(−4π₀M) − M·exp(−e^(−8L)M/(8n⁵)) − exp(−ε²M/(32n⁵)) > 0,

because 4π₀ is smaller than e^(−8L)/(16n⁵) = n^(−5.2)/16 and than ε²/(64n⁵) = n^(−6)/16384, and
because e^(−8L)M/(16n⁵) ≥ ln(2M) and ε²M/(64n⁵) ≥ ln 2: each subtracted term is then less than half of
exp(−4π₀M).
Fix such an f. Put κ = e^(−4L)/2. Then

(a) |C(w)| ≥ κM for all w,  (b) deg_Λ(y) ≥ κM for all y,  (c) 𝒢 ≤ εM³ with ε = κ³e^(−8L)/2.

## Step 6. Hall's condition

This step is verified in Lean: `Hall.lean`, `exists_matching_of_second_moment`, with p₀ = e^(−4L). The
hypothesis there, κ + εM < κ³·M·p₀², is the inequality e^(8L)/κ + εe^(8L)M/κ² < κM used below.

Let ∅ ≠ S ⊆ O. If |S| ≤ κM then |N_Λ(S)| ≥ κM ≥ |S| by (a). If |S| > M − κM then every y has a
neighbour in S by (b), so N_Λ(S) = Y. Otherwise suppose |N_Λ(S)| < |S| and choose
T ⊆ Y ∖ N_Λ(S) with |T| = τ := ⌈κM⌉ (possible since |Y ∖ N_Λ(S)| > M − |S| ≥ κM). Every w ∈ S has
C(w) ∩ T = ∅.

For any w let μ(w) = Σ_{y∈T} π_w(y) ≥ e^(−4L)τ. Then

Σ_w (|C(w) ∩ T| − μ(w))² = Σ_{y,y′∈T} Σ_w ξ_w(y)ξ_w(y′) ≤ τM + 𝒢 ≤ τM + εM³.

Each w ∈ S contributes μ(w)² ≥ e^(−8L)τ², so |S| ≤ e^(8L)(M/τ + εM³/τ²) ≤ e^(8L)/κ + εe^(8L)M/κ²
= e^(8L)/κ + κM/2 < κM, contradicting |S| > κM. Hence Hall's condition holds, Λ has a perfect
matching g, and (f, g) embeds Qₙ in G. ∎

## What survives for constant degree: the kill-step criterion

The following holds for every δ ≤ 1/10, not only δ = O(log n / n). It isolates the one event that can
destroy a candidate set.

Fix w ∈ O and list its neighbours u₁, …, uₙ so that neighbours in different blocks come first. Put
C₀ = Y, C_j = C_{j−1} ∖ P(f(u_j)) and ℓ_j = |C_{j−1} ∩ P(f(u_j))| / |C_{j−1}|, so |C(w)| = M·∏(1 − ℓ_j).

**Proposition K.** With the partition of Claim 2 (all |D(y) ∩ X_q| ≤ 2δm),

P( |C(w)| < M·e^(−7δn) ) ≤ exp(−2δ²n) + P( ℓ_j > 4/5 for some j ).

*Proof.* If C_{j−1} is empty put ℓ_j = 0; then an earlier ℓ_i equals 1, which is covered by the last
term. Conditionally on the first j − 1 images, E ℓ_j is the average over y ∈ C_{j−1} of the
probability that f(u_j) ∈ D(y), which is at most 2δm/(m − b) ≤ 2.1δ. The differences
ℓ_j − E[ℓ_j | past] form a martingale difference sequence with values in an interval of length 1 whose
endpoints are determined by the past, so the Azuma–Hoeffding inequality in its range form gives
P(Σ ℓ_j ≥ 3.1δn) ≤ exp(−2δ²n). For ℓ ≤ 4/5 convexity gives
−ln(1 − ℓ) ≤ (5·ln 5/4)·ℓ ≤ 2.02ℓ. So if no ℓ_j exceeds 4/5 and Σ ℓ_j ≤ 3.1δn, then
|C(w)| ≥ M·exp(−2.02·3.1δn) ≥ M·e^(−7δn). ∎

So a candidate set can become small only through a *kill step*: one neighbour whose set P(x) contains
more than 80% of the current candidate set. A kill step needs |C_{j−1}| ≤ 1.25δM. In Theorem L the
candidate sets never get that small. For constant δ they do, and whether kill steps occur depends on
the structure of H. The next two statements are heuristics, not proved here: kill steps should not
occur when H behaves like a random graph, and for disjoint complete bipartite graphs with sides δM
they occur with probability close to 1 under a random placement once n ≫ (1/δ)·ln(1/δ).
For δ ≥ (ln 2)/7 the bound M·e^(−7δn) is below 1, so the proposition has content only for smaller δ.

## Where the method stops (heuristic)

The argument needs the candidate fraction e^(−4δn) to stay above the size δ of a single set P(x)
(otherwise one neighbour can remove a whole candidate set and no bounded-difference inequality helps).
That forces δn = O(log n). For δ constant the candidate sets have relative size e^(−Θ(n)), and for
structured H (for example disjoint complete bipartite graphs with sides δM) a random placement leaves
most C(w) empty. A proof of Erdős 1035 has to choose f in a way adapted to H; this document does not do that.

## Tools used

- Chernoff bound for the hypergeometric distribution.
- McDiarmid's bounded-differences inequality for independent variables.
- The Azuma–Hoeffding inequality (range form), only in Proposition K.
- The asymmetric Lovász local lemma, in the form P(∩ B̄_w) ≥ ∏ (1 − x_w).
- Hall's theorem.
