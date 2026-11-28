# Spanning hypercubes when the complement has no large dense spot (constant degree)

Status: human-style proof written by an AI on 2026-11-28. **Not formalized in Lean.** A second AI agent
refereed Theorem P line by line (recomputing every inequality, reading the Lu–Székely paper, and
brute-forcing the cube identities for n ≤ 7) and found the proof correct; no human has checked it.
A third AI agent refereed Theorem P′ at the end in the same way (full reconstruction, constants recomputed
to 40 digits) and found it correct after one numerical repair, which is included below. Neither result
settles Erdős 1035: complements with large dense spots are not covered.

## Statement

Let 0 < c ≤ 1/100 be a fixed constant, γ = 3c, M = 2^(n−1). Let X, Y be sets of size M and H′ ⊆ X × Y a bipartite graph
(the pairs that must be avoided). Write P(x) ⊆ Y and D(y) ⊆ X for the neighbourhoods. Assume

- (D) every vertex has H′-degree at most cM;
- (U) for every C ⊆ Y with |C| ≥ M^(1−4γ), at most M^(1−3γ) vertices x satisfy |P(x) ∩ C| > 2c·|C|.

**Theorem P.** For n ≥ n₀(c) there are bijections f : E → X and g : O → Y (E, O the even and odd
vertices of Qₙ) such that f(u)g(w) ∉ H′ for every edge uw of Qₙ.

Consequently, for n ≥ n₀(c), a graph G on 2ⁿ vertices contains a spanning Qₙ as soon as some bisection
(X, Y) of its vertex set makes the complement of G between X and Y satisfy (D) and (U).
A random bipartite graph of density strictly below c satisfies (D) and (U) with high probability
(Chernoff plus a union bound over the sets C and over the sets of exceptional x). So the theorem gives,
from a deterministic property, that random graphs of density above 1 − c contain a spanning cube; this
is much weaker than the known random-graph results (density above 1/2 by Alon–Füredi, above 1/4 by Riordan).
The proof gives n₀(1/100) ≈ 4200 and n₀(c) of order (1/c)·log(1/c).

Note (1 − 2c)ⁿ ≥ M^(−γ) for large n, because log₂(1/(1−2c)) ≤ 2.95c < γ.

## Proof

Let f be a uniformly random bijection E → X. For w ∈ O let C(w) = {y : D(y) ∩ f(N(w)) = ∅} and let Λ
be the bipartite graph on O ∪ Y with w ~ y iff y ∈ C(w). We need a perfect matching of Λ.

**Step A (one vertex).** Fix w, an ordering u₁, …, uₙ of N(w) and a set T ⊆ Y with |T| ≥ M^(1−3γ).
Put C₀ = T and C_j = C_{j−1} ∖ P(f(u_j)). Call step j exceptional if
|P(f(u_j)) ∩ C_{j−1}| > 2c|C_{j−1}|, and let τ be the first exceptional step. If τ > j − 1, then
|C_{j−1}| ≥ (1 − 2c)^(j−1)|T| ≥ M^(1−4γ), so (U) applies to C_{j−1}: given the first j − 1 images,
f(u_j) is uniform on the remaining M − j + 1 vertices and step j is exceptional with probability at
most M^(1−3γ)/(M − n) ≤ 2M^(−3γ). Hence P(τ ≤ n) ≤ 2n·M^(−3γ), and if τ > n then
|C(w) ∩ T| ≥ (1 − 2c)ⁿ|T| ≥ |T|·M^(−γ). So

P( |C(w) ∩ T| < |T|·M^(−γ) ) ≤ 2n·M^(−3γ).   (1)

For T = Y the same bound holds conditionally on f(u₁) = x, for any fixed x: the first step removes
|P(x)| ≤ cM ≤ 2c|C₀| elements, so it is never exceptional, and the remaining steps are as before. So

P( |C(w)| < M^(1−γ) | f(u) = x ) ≤ 2n·M^(−3γ) for every u ∈ N(w) and x ∈ X.   (2)

**Step B (all odd vertices; local lemma for random injections).** Let B_w be the event
|C(w)| < M^(1−γ). It is a disjoint union of canonical events {f(u_i) = x_i for all i}. By Theorem 1 of
Lu and Székely (Electron. J. Combin. 14 (2007), R63), for canonical events in the uniform space of
injections the conflict graph (two events conflict if they assign different images to a common vertex
or the same image to different vertices) is a negative dependency graph, so the lopsided local lemma
(their Lemma 3, due to Erdős and Spencer) applies. Take x_A = 2P(A) for
every canonical event A ⊆ B_w. The total probability of the canonical events conflicting with A is at
most the sum of P(B_{w′}) over the ≤ n² vertices w′ with N(w′) ∩ N(w) ≠ ∅, plus the sum over the n
images x of A, over vertices u′ and over the n vertices w′ ∋ u′ of P(B_{w′}, f(u′) = x); by (1) and (2)
this is at most 2n³M^(−3γ) + 2n³M^(−3γ) ≤ 1/4. Hence the local lemma condition holds and

P(no B_w) ≥ ∏_A (1 − 2P(A)) ≥ exp(−4·Σ_w P(B_w)) ≥ exp(−8n·M^(1−3γ)).   (3)

**Step C (degrees of y).** deg_Λ(y) = M − |N_Q(f⁻¹(D(y)))|, where f⁻¹(D(y)) is a uniformly random
subset of E of size d ≤ cM. For each w the probability that N(w) misses this subset is
∏_{i<n} (1 − d/(M − i)) ≥ (1 − 1.01c)ⁿ (using M ≥ 101n), so E deg_Λ(y) ≥ M(1 − 1.01c)ⁿ ≥ 2M^(1−γ/2).
Exchanging two values of f changes deg_Λ(y) by at most 2n, so by the Azuma–Hoeffding inequality for
the Doob martingale that reveals the values of f one at a time

P( deg_Λ(y) < M^(1−γ/2) ) ≤ 2·exp(−M^(1−γ)/(8n²)).   (4)

**Step D (no large empty rectangle).** Let t₀ = ⌈M^(1−2.5γ)⌉. For T₀ ⊆ Y with |T₀| = t₀ let
Z(T₀) = #{w : C(w) ∩ T₀ = ∅}. By (1) (note t₀ ≥ M^(1−3γ)), E Z(T₀) ≤ 2n·M^(1−3γ). Exchanging two
values of f changes Z(T₀) by at most 2n, so

P( Z(T₀) ≥ 2n·M^(1−3γ) + n²·M^(1−1.2γ) ) ≤ exp(−n²·M^(1−2.4γ)/8).   (5)

There are at most exp(n·t₀) = exp(n·M^(1−2.5γ)) sets T₀.

**Combining.** The probabilities in (4) (times M) and in (5) (times the number of sets T₀) are far
smaller than the bound (3), because 1 − γ > 1 − 3γ and 1 − 2.4γ > 1 − 2.5γ > 1 − 3γ. So there is f with

(a) |C(w)| ≥ M^(1−γ) for all w;  (b) deg_Λ(y) ≥ M^(1−γ/2) for all y;
(c) Z(T₀) ≤ z₀ := 2n²·M^(1−1.2γ) for all T₀ of size t₀.

**Step E (Hall).** Let ∅ ≠ S ⊆ O. If |S| ≤ M^(1−γ), then |N_Λ(S)| ≥ |S| by (a). If
|S| > M − M^(1−γ/2), then N_Λ(S) = Y by (b). Otherwise suppose |N_Λ(S)| < |S| and let
T = Y ∖ N_Λ(S); then |T| > M − |S| ≥ M^(1−γ/2) ≥ t₀. Choose T₀ ⊆ T of size t₀. Every w ∈ S has
C(w) ∩ T₀ = ∅, so |S| ≤ Z(T₀) ≤ z₀ < M^(1−γ), contradicting |S| > M^(1−γ). Hence Λ has a perfect
matching g. ∎

## A variant with a different hypothesis (Theorem P′)

Let 0 < c ≤ 2·10⁻⁴ be fixed, γ = 1162c and ρ = 2875c. Replace (U) by

- (K) for every C ⊆ Y with |C| ≥ M^(1−4γ), at most M^(1−3γ) vertices x satisfy |P(x) ∩ C| > 0.8·|C|.

**Theorem P′.** Under (D) and (K) the conclusion of Theorem P holds for n ≥ n₀(c). Here n₀(c) ≥ 1265
for every c, and n₀(c) is of order (1/c)·log(1/c).

At equal c the hypotheses (K) and (U) are incomparable. (K) has the weaker threshold (0.8 instead of 2c),
but it speaks about smaller sets (M^(1−4648c) and M^(1−3486c) instead of M^(1−12c) and M^(1−9c)), and
Theorem P′ needs a smaller c. So Theorem P′ does not contain Theorem P.

*Proof.* Only Step A changes. Fix w, an ordering u₁, …, uₙ of N(w) and a set T ⊆ Y with
|T| ≥ M^(1−3γ). Define C_j as in Step A and let ℓ_j = |P(f(u_j)) ∩ C_{j−1}|/|C_{j−1}| (and ℓ_j = 0 if
C_{j−1} = ∅).

(i) Given the first j − 1 images, f(u_j) is uniform on the M − j + 1 unused vertices, and the sum of
|P(x) ∩ C_{j−1}| over all x equals the sum of |D(y)| over y ∈ C_{j−1}, which is at most cM·|C_{j−1}| by (D)
for the vertices of Y. So E[ℓ_j | past] ≤ cM/(M − n + 1) ≤ 1.01c =: μ.

(ii) Since e^(λℓ) ≤ 1 + (e^λ − 1)ℓ on [0, 1], we get E[e^(λℓ_j) | past] ≤ exp((e^λ − 1)μ), hence
P(Σ ℓ_j ≥ t) ≤ exp((e^λ − 1)μn − λt). With e^λ = t/(μn) this is e^(−μn)·(eμn/t)^t. For t = 400cn the
bound equals 2^(−2876.1cn) ≤ 2^(−2875cn) ≤ M^(−ρ). (The factor e^(−μn) is needed for the constant 2875:
without it the bound is only 2^(−2874.7cn).)

(iii) Let G_j be the event that ℓ_i ≤ 0.8 for all i ≤ j and ℓ₁ + … + ℓ_j ≤ 400cn. Because
−ln(1 − ℓ) ≤ 2.012ℓ on [0, 0.8], on G_j we have |C_j| ≥ |T|·exp(−804.8cn) ≥ |T|·M^(−γ) for n ≥ 1265, and
this is at least M^(1−4γ). So on G_{j−1} hypothesis (K) applies to C_{j−1}, and the probability of
G_{j−1} together with ℓ_j > 0.8 is at most M^(1−3γ)/(M − n + 1) ≤ 2M^(−3γ).

(iv) The complement of G_n is contained in the union of {Σ ℓ_i > 400cn} and of the events
G_{j−1} ∩ {ℓ_j > 0.8}. On G_n we have |C(w) ∩ T| ≥ |T|·M^(−γ). So for large n (note 3γ − ρ = 611c > 0)

P( |C(w) ∩ T| < |T|·M^(−γ) ) ≤ 2n·M^(−3γ) + 2^(−2876cn) ≤ 2M^(−ρ).   (1′)

(v) For T = Y and given f(u₁) = x, the first step has ℓ₁ = |P(x)|/M ≤ c by (D) for x, and the remaining
steps are as before. So

P( |C(w)| < M^(1−γ) | f(u) = x ) ≤ 2M^(−ρ) for every u ∈ N(w) and x ∈ X.   (2′)

Steps B–E are repeated with p = 2M^(−ρ) in place of 2n·M^(−3γ).

- Step B: the conflicting probability is at most 2n²p = 4n²·M^(−ρ) ≤ 1/4, and P(no B_w) ≥ exp(−8M^(1−ρ)).
- Step C is unchanged. Its failure probability 2M·exp(−M^(1−γ)/(8n²)) is far below exp(−8M^(1−ρ)),
  because ρ > γ.
- Step D keeps t₀ = ⌈M^(1−2.5γ)⌉ and the deviation n²·M^(1−1.2γ). Now E Z(T₀) ≤ 2M^(1−ρ), and the
  exponent n²·M^(1−2.4γ)/8 of the deviation bound exceeds n·M^(1−2.5γ) + 8M^(1−ρ) because ρ > 2.4γ
  (2875 > 2788.8). So z₀ = 2M^(1−ρ) + n²·M^(1−1.2γ) < M^(1−γ).
- Step E is unchanged. ∎

The constants are forced as follows. γ/c must exceed 804.8/ln 2 ≈ 1161.1, and ρ/c can be at most 2876.1.
Step D as written needs ρ > 2.4γ, and 4γ < 1 forces c < 1/4648.

## A hypothesis on codegrees only (Theorem S)

Status of this section: written by an AI on 2026-11-28. A second AI agent refereed it (every step
reconstructed; Claim 1 and the variance identity checked in exact arithmetic, the identity by enumerating
all injective tuples for small M and n) and found Theorem S and its proof correct. It found that the
example given after the proof was wrong; the example below is the corrected one. Its other corrections
to the wording are included. No human has checked it.

For y, y′ ∈ Y (y = y′ is allowed) let

ε(y, y′) = |D(y) ∩ D(y′)|/M − |D(y)|·|D(y′)|/M²  and  ε⁺ = max(ε, 0).

This is the excess of the common neighbourhood over what independent neighbourhoods would give. Let
0 < c ≤ 1/100, γ = 3c and η = 20c. Replace (U) by

- (E) the sum of exp(1.05·n·ε⁺(y, y′)) − 1 over all ordered pairs (y, y′) ∈ Y × Y is at most M^(2−η).

**Theorem S.** Under (D) and (E) the conclusion of Theorem P holds for n ≥ n₀(c). (The referee computed
that the proof needs n ≥ 3989 for c = 1/100 and n ≥ 52 245 for c = 1/1000; the binding condition is
z₀ < M^(1−γ) in Step D.)

(E) is one inequality on the codegrees of the vertices of Y. A random bipartite graph of density below c
satisfies it with high probability: for y ≠ y′ the excess is at most M^(−1/2+o(1)), and the M terms with
y = y′ contribute at most M·M^(1.52c) in total.

*Proof.* Let f be a uniformly random bijection E → X, and define C(w) and Λ as in the proof of
Theorem P. Fix w ∈ O, let u₁, …, uₙ be its neighbours, and write d(y) = |D(y)|. The images f(u₁), …, f(uₙ)
are a uniformly random sequence of n distinct vertices. So

s(y) := P(y ∈ C(w)) = ∏_{i<n} (1 − d(y)/(M − i)),
s(y, y′) := P(y ∈ C(w) and y′ ∈ C(w)) = ∏_{i<n} (1 − |D(y) ∪ D(y′)|/(M − i)).

*Claim 1.* For large n, s(y, y′) ≤ s(y)·s(y′)·exp(1.05·n·ε⁺(y, y′)). Fix i < n and put a = d(y)/(M − i),
b = d(y′)/(M − i), e = |D(y) ∩ D(y′)|/(M − i). The i-th factor of s(y, y′)/(s(y)s(y′)) is
(1 − a − b + e)/((1 − a)(1 − b)) = 1 + (e − ab)/((1 − a)(1 − b)). Here

e − ab = (|D(y) ∩ D(y′)|·(M − i) − d(y)d(y′))/(M − i)² ≤ ε⁺(y, y′)·(M/(M − n))²,

and (1 − a)(1 − b) ≥ (1 − cM/(M − n))² by (D). For large n the quotient is at most 1.05·ε⁺(y, y′), because
c ≤ 1/100. So every factor is at most exp(1.05·ε⁺(y, y′)).

*Claim 2.* s(y) ≥ (1 − 1.01c)ⁿ ≥ 2M^(−γ/2) for large n, as in Step C of Theorem P.

*Weighted candidates.* For a non-empty T₀ ⊆ Y let Φ(T₀) be the sum of 1/s(y) over y ∈ C(w) ∩ T₀, divided
by |T₀|. Then E Φ(T₀) = 1, and by Claim 1 and (E)

Var Φ(T₀) = |T₀|^(−2)·Σ_{y,y′∈T₀} (s(y, y′)/(s(y)s(y′)) − 1) ≤ (M/|T₀|)²·M^(−η).

(Every term is at most the corresponding non-negative term of (E).) By Chebyshev's inequality

P( C(w) ∩ T₀ = ∅ ) ≤ P( Φ(T₀) = 0 ) ≤ (M/|T₀|)²·M^(−η).   (1″)

For T₀ = Y: if Φ(Y) ≥ 1/2, then |C(w)| ≥ (M/2)·min_y s(y) ≥ M^(1−γ/2) by Claim 2. Hence

P( |C(w)| < M^(1−γ) ) ≤ P( Φ(Y) < 1/2 ) ≤ 4M^(−η).

*The conditional bound.* Fix x ∈ X and condition on f(u₁) = x. The other images are a uniformly random
sequence of n − 1 distinct vertices of X ∖ {x}. A vertex y ∈ P(x) is not in C(w). For y ∉ P(x) the set
D(y) lies in X ∖ {x}, so the conditional probability of y ∈ C(w) is
s′(y) = ∏_{1≤i<n} (1 − d(y)/(M − i)) = s(y)/(1 − d(y)/M) ≥ s(y), and for two such vertices the quotient
s′(y, y′)/(s′(y)s′(y′)) is the product of the factors i = 1, …, n − 1 of Claim 1. So it is at most
exp(1.05·n·ε⁺(y, y′)), with the same ε. Let Φ′ be the sum of 1/s′(y) over y ∈ C(w), divided by M. Then
E Φ′ = |Y ∖ P(x)|/M ≥ 1 − c and Var Φ′ ≤ M^(−η), so P(Φ′ < 1/2) ≤ M^(−η)/(1/2 − c)² ≤ 5M^(−η). If
Φ′ ≥ 1/2, then |C(w)| ≥ (M/2)·min s′(y) ≥ M^(1−γ). Hence

P( |C(w)| < M^(1−γ) | f(u) = x ) ≤ 5M^(−η) for every u ∈ N(w) and x ∈ X.   (2″)

Steps B–E of Theorem P are now repeated with p = 5M^(−η).

- Step B: the conflicting probability is at most 2n²p ≤ 1/4, and P(no B_w) ≥ exp(−4Mp) = exp(−20M^(1−η)).
- Step C is unchanged. Its failure probability is far below exp(−20M^(1−η)), because η > γ.
- Step D keeps t₀ = ⌈M^(1−2.5γ)⌉ and the deviation n²·M^(1−1.2γ). By (1″), E Z(T₀) ≤ M^(1+5γ−η). The
  exponent n²·M^(1−2.4γ)/8 of the deviation bound exceeds n·M^(1−2.5γ) + 20M^(1−η), because η > 2.4γ. So
  z₀ = M^(1+5γ−η) + n²·M^(1−1.2γ) < M^(1−γ), because η − 5γ = 5c > γ.
- Step E is unchanged. ∎

**An example covered by Theorem S and not by Theorems P and P′.** Take a random bipartite graph of
density 0.9c and add a complete bipartite graph 𝒜 × C with |𝒜| = |C| = ⌈M^(1−8c)⌉. Then (D) holds with the
constant c, and (D) can hold with another constant c′ only if c′ ≥ 0.9c·(1 − o(1)). For every such
c′ ≤ 1/100, and for both choices of the roles of X and Y, hypothesis (U) fails: the set C (or 𝒜) has at
least M^(1−12c′) elements, and more than M^(1−9c′) vertices are adjacent to all of it, because 8c < 8.1c.
Hypothesis (K) fails as well: both sets are larger than the two thresholds of (K). Hypothesis (E) holds
with the constant c: two vertices of C have excess about M^(−8c), so the pairs inside C contribute about
n·M^(2−24c), and the other pairs contribute M^(3/2+o(1)) as in a random graph. (An earlier version of this
example, with density c/2 and a smaller set C, was wrong: the referee showed that Theorem P covers it
after exchanging the roles of X and Y.) The hypotheses (E) and (U) were not compared in general.

**The same computation as a criterion (not used in a proof).** For independent choices the variance of
Φ(Y) has a closed form: it is the average over all ordered pairs (y, y′), including y = y′, of
(1 + ε(y, y′)/((1 − p)(1 − p′)))ⁿ − 1, where p and p′ are the densities of D(y) and D(y′). Consider M^θ
disjoint sets C_i of size M^(1−θ) that cover Y, with random sets 𝒜_i ⊆ X of measure c/2, and let H′ be the
union of the complete bipartite graphs 𝒜_i × C_i. For two vertices of the same C_i the term is
(1 − c/2)^(−n) − 1, and the variance is about M^(0.72c)·M^(−θ). It is small exactly when a set C_i still has
candidates at many places, that is, when |C_i| is much smaller than M·(1 − c/2)ⁿ. So the second moment
recognizes the complete bipartite pieces that defeat a random placement (`NOTES.md`, 追記4). What the proof
of Theorem S needs is more: a bound that is a negative power of M. `NOTES.md` (追記17) explains why a bound
of constant size is not enough for the argument used here.

## What is not covered

Fix the bisection and the roles of X and Y. Then Theorem P′ does not apply exactly when (K) fails: there
are sets 𝒜 ⊆ X, C ⊆ Y with |𝒜| > M^(1−3γ), |C| ≥ M^(1−4γ) (γ = 1162c) such that every x ∈ 𝒜 is adjacent
in H′ to more than 80% of C. By (D) both sides have fewer than 1.25cM vertices. The sides are of size
M^(1−o(1)) only as c → 0; at c = 2·10⁻⁴ they are about M^0.30 and M^0.07.

For a given graph, the failure of (K) is necessary but not sufficient for not being covered. The theorem
can also be applied with the roles of X and Y exchanged, or with another bisection, and Theorem P may
apply with some constant c′ ≥ c ((D) is monotone in c, but (U) is not, so (U) must be checked for c′).

If a piece 𝒜 × C is complete, the embedding must have no cube edge between f⁻¹(𝒜) and g⁻¹(C). When such
pieces are large and numerous, f cannot be uniformly random. No general argument for choosing f in that
situation is given here, and this is the open part of Erdős 1035.

## Tools used

- Lopsided local lemma in the space of random injections (Lu–Székely, 2007).
- Azuma–Hoeffding inequality for the Doob martingale of a uniformly random bijection.
- Exponential supermartingale (Chernoff-type) bound for adapted [0, 1]-valued sequences (only in P′).
- Hall's theorem.
