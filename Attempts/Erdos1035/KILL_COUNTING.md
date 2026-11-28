# A counting lemma for candidate sets (Lemma K)

Status: human-style proof written by an AI on 2026-11-28. A second AI agent refereed it (each step
reconstructed, the deterministic part and the counting claim tested on tens of thousands of small
instances, the inequality compared with exact probabilities in several models) and found the lemma
correct as stated; its corrections to the text are included. No human has checked it. **Formalized in Lean
on 2026-11-28** (`KillCounting.lean`: Lemma K, and Lemma K′ for the uniform distribution on a finite set of
tuples). This lemma is one ingredient of a plan whose other parts are not written. It does not settle
Erdős 1035 and does not by itself improve any bound stated in this folder.

## What the lemma is for

In the labelling form of the problem (`STRUCTURED_CASE.md`), a position of the cube has m + 1 neighbouring
labels. Each neighbour carries a vertex x and removes the set P(x) from the candidates of that position.
The position is bad if too few candidates remain. If a single vertex could remove most of the current
candidates with probability about κ, a direct estimate gives a bad position with probability about nκ.
That is not small enough for the local lemma. Lemma K shows that, under a condition on every subset, a bad
position needs r + 1 separate rare events, so the probability is about (nκ)^(r+1).

## Statement

Let T be a finite set with N elements, and let n ≥ 1. Let 𝐏 be a random subset of T and let P₁, …, Pₙ be
independent copies of 𝐏. Let r ≥ 0 be an integer. Let μ, κ, η₀, η₁ ∈ (0, 1) and t ≥ μn, with η₁ ≤ 1/2
and (r + 1)·η₀ ≤ 1/2. Put

η₂ = min(η₁/2, 1/(2(r + 1)))  and  m⋆ = (N/2)·e^(−1.39t).

Assume

- (S1) Pr(y ∈ 𝐏) ≤ μ for every y ∈ T;
- (S2) |𝐏| ≤ η₀·N always;
- (S3) Pr(|𝐏 ∩ C| > η₂·|C|) ≤ κ for every C ⊆ T with |C| ≥ m⋆.

**Lemma K.** Let R = T ∖ (P₁ ∪ … ∪ Pₙ). Then

Pr( |R| < m⋆ ) ≤ (nκ)^(r+1) + (r + 1)·n^r·(eμn/t)^t.

The bound says something only if nκ < 1 and t > eμn. The parameter η₁ enters only through η₂; the case
η₁ = 1/2 implies the others. If ⌈m⋆⌉ < 1/η₂, then (S3) for small sets C forces κ ≥ max_y Pr(y ∈ 𝐏).

## Proof

**Chains.** For J ⊆ {1, …, n} let T_J = T ∖ ⋃_{j∈J} P_j, and let D^J_i = T_J ∖ (P₁ ∪ … ∪ P_i) for
0 ≤ i ≤ n. Call (D^J_i) the chain on T_J. A set P_j with j ∈ J is disjoint from T_J and does not change
the chain. Put λ^J_i = |P_i ∩ D^J_{i−1}|/|D^J_{i−1}| (and λ^J_i = 0 if D^J_{i−1} is empty). Call step i
*heavy* for the chain on T_J if |D^J_{i−1}| ≥ m⋆ and λ^J_i > η₁. The final set D^J_n equals R for every
J, because ⋃_{j∈J} P_j ⊆ P₁ ∪ … ∪ Pₙ.

**Tail event.** For J with |J| ≤ r let Tail(J) be the event that the sum of λ^J_i over i ∉ J is at most
t. Fix J. For i ∉ J the set P_i is independent of (P_j)_{j∈J} and of P₁, …, P_{i−1}, and D^J_{i−1} is
determined by these sets. So by (S1)

E[λ^J_i | (P_j)_{j∈J}, P₁, …, P_{i−1}] = (1/|D^J_{i−1}|)·Σ_{y ∈ D^J_{i−1}} Pr(y ∈ 𝐏) ≤ μ.

The variables λ^J_i lie in [0, 1] and there are n − |J| ≤ n of them. For such variables
Pr(Σ λ ≥ t) ≤ exp((e^s − 1)μn − st) for every s ≥ 0, and s = ln(t/(μn)) gives at most (eμn/t)^t (for
t = μn this is the trivial bound 1). The number of sets J with |J| ≤ r is at most (r + 1)·n^r. Hence the
event 𝒯 that Tail(J) holds for all J with |J| ≤ r fails with probability at most (r + 1)·n^r·(eμn/t)^t.

**Step 1: on 𝒯, a small final set gives r + 1 heavy steps of a special form.** Assume 𝒯 and |R| < m⋆.
We define indices h₁ > h₂ > … > h_{r+1}. Suppose h₁ > … > h_{s−1} are defined, where 1 ≤ s ≤ r + 1,
and let J = {h₁, …, h_{s−1}}.

By (S2), |T_J| ≥ (1 − (s − 1)η₀)·N ≥ N/2 ≥ m⋆. The chain on T_J ends in R, which has fewer than m⋆
elements. Let σ be the first index i with |D^J_i| < m⋆. Some step i ≤ σ is heavy for this chain.
Otherwise every step i ≤ σ has |D^J_{i−1}| ≥ m⋆ and λ^J_i ≤ η₁ ≤ 1/2, and since
−ln(1 − λ) ≤ 1.39·λ on [0, 1/2] and Tail(J) holds,

|D^J_σ| = |T_J|·∏_{i ≤ σ} (1 − λ^J_i) ≥ (N/2)·e^(−1.39t) = m⋆,

a contradiction. Let h_s be the largest heavy step i ≤ σ of the chain on T_J.

We check h_s < h_{s−1} for s ≥ 2. Write J′ = J ∖ {h_{s−1}} and h = h_{s−1}; so h was chosen as the
largest heavy step up to the first index σ′ at which the chain on T_{J′} drops below m⋆. For i ≥ h the
two chains agree: D^J_i = D^{J′}_i, because D^{J′}_i is already disjoint from P_h. Step h is not heavy
for the chain on T_J, because P_h is disjoint from T_J. If |D^J_i| < m⋆ for some i < h, then σ < h and
h_s ≤ σ < h. Otherwise σ ≥ h, and then σ = σ′ and the steps i with h < i ≤ σ are the same for both
chains; none of them is heavy by the choice of h. In both cases h_s < h.

So we get h₁ > … > h_{r+1}. Let H = {h₁, …, h_{r+1}}, z_s = P_{h_s}, and

A_s = T ∖ ⋃ { P_i : i < h_s, i ∉ H }.

The set of the chain on T_{h₁,…,h_{s−1}} before step h_s is T minus z₁, …, z_{s−1} minus all P_i with
i < h_s. The indices h_{s′} with s′ > s are smaller than h_s. So this set is

D_s = A_s ∖ ⋃_{s′ ≠ s} z_{s′},

and heaviness of step h_s says: |D_s| ≥ m⋆ and |z_s ∩ D_s| > η₁·|D_s|.   (G_s)

This is a statement about the final configuration. It does not matter that the indices h_{s′} with
s′ > s were chosen after h_s, because Step 3 takes a union over all fixed sets H.

**Step 2: a counting claim.** *Claim Q(k).* Let 1 ≤ k ≤ r + 1, let A₁, …, A_k ⊆ T be fixed sets and let
z₁, …, z_k be independent copies of 𝐏. With D_s = A_s ∖ ⋃_{s′≠s} z_{s′}, the probability that (G_s)
holds for all s ≤ k is at most k!·κ^k.

For k = 1 we have D₁ = A₁. If |A₁| < m⋆ the event is empty. Otherwise (G₁) implies
|z₁ ∩ A₁| > η₁|A₁| ≥ η₂|A₁|, since η₂ ≤ η₁/2, and by (S3) the probability is at most κ.

Let k ≥ 2. If |A_k| < m⋆ the event is empty, because (G_k) needs |D_k| ≥ m⋆ and D_k ⊆ A_k; so assume
|A_k| ≥ m⋆. Suppose all (G_s) hold. Let U = z₁ ∪ … ∪ z_{k−1}, so D_k = A_k ∖ U. If
|A_k ∩ U| ≤ |A_k|/2, then |D_k| ≥ |A_k|/2 and
|z_k ∩ A_k| ≥ |z_k ∩ D_k| > η₁|D_k| ≥ (η₁/2)·|A_k| ≥ η₂|A_k|. If |A_k ∩ U| > |A_k|/2, then some
s < k has |z_s ∩ A_k| > |A_k|/(2(k − 1)) ≥ η₂|A_k|. So the event F_s = {|z_s ∩ A_k| > η₂|A_k|} holds
for some s ≤ k, and Pr(F_s) ≤ κ by (S3). Fix s and condition on z_s. For s′ ≠ s the set D_{s′} equals
(A_{s′} ∖ z_s) minus the sets z_{s″} with s″ ∉ {s, s′}. So the remaining conditions are those of Q(k − 1)
for the fixed sets A_{s′} ∖ z_s, and their conditional probability is at most (k − 1)!·κ^(k−1). As F_s
depends only on z_s, the total is at most k·κ·(k − 1)!·κ^(k−1) = k!·κ^k. This proves Q(k).

**Step 3: conclusion.** Fix a set H = {h₁ > … > h_{r+1}} of indices and condition on all P_i with i ∉ H.
Then the sets A_s are fixed and z₁, …, z_{r+1} are independent copies of 𝐏. By Q(r + 1) the conditions
(G₁), …, (G_{r+1}) hold together with probability at most (r + 1)!·κ^(r+1). There are at most
n^(r+1)/(r + 1)! sets H. By Step 1,

Pr( |R| < m⋆ and 𝒯 ) ≤ (n^(r+1)/(r + 1)!)·(r + 1)!·κ^(r+1) = (nκ)^(r+1).

Adding the probability that 𝒯 fails gives the lemma. ∎

## A conditional version (Lemma K′)

Status of this section: written by an AI on 2026-11-28. A second AI agent refereed it (it checked that the
four points below cover every use of independence in the proof of Lemma K) and found Lemma K′ correct as
stated; its clarification of the last remark is included. No human has checked it.

In the application the sets P₁, …, Pₙ are not independent: they come from random bijections. The
proof above uses independence only through conditional bounds, so it gives the following.

**Lemma K′.** Let T be a finite set, let N > 0 be a real number and let n ≥ 1, r ≥ 0 be integers. Let
μ, κ, η₀ ∈ (0, 1), t ≥ μn and a ≥ 0 with (a + r + 1)·η₀ ≤ 1/2, and assume |T| ≥ (1 − aη₀)·N. Put

η₂ = min(1/4, 1/(2(r + 1)))  and  m⋆ = (N/2)·e^(−1.39t).

Let ξ₁, …, ξₙ be random variables with finitely many values and let P_i ⊆ T be a function of ξ_i.
Assume that for every i and every value of (ξ_j)_{j≠i} that has positive probability, conditionally on
that value,

- (S1′) Pr(y ∈ P_i) ≤ μ for every y ∈ T;
- (S2) |P_i| ≤ η₀·N;
- (S3′) Pr(|P_i ∩ C| > η₂·|C|) ≤ κ for every C ⊆ T with |C| ≥ m⋆ (C may depend on the value of
  (ξ_j)_{j≠i}).

Then Pr( |T ∖ (P₁ ∪ … ∪ Pₙ)| < m⋆ ) ≤ (nκ)^(r+1) + (r + 1)·n^r·(eμn/t)^t.

*Proof.* Follow the proof of Lemma K with η₁ = 1/2. Four points change.

1. Size of T_J. For |J| ≤ r, (S2) gives |T_J| ≥ |T| − rη₀N ≥ (1 − (a + r)η₀)·N ≥ N/2 ≥ m⋆. This is
   the only place where the size of T is used.
2. Tail event. Fix J and let ℱ_i be generated by (ξ_j)_{j∈J} and ξ₁, …, ξ_i. For i ∉ J the set
   D^J_{i−1} is determined by variables ξ_j with j ≠ i, so (S1′) and the tower property give
   E[λ^J_i | ℱ_{i−1}] ≤ μ. For i ∈ J we have λ^J_i = 0. The bound
   Pr(Σ λ^J_i ≥ t) ≤ (eμn/t)^t holds for [0, 1]-valued adapted variables with conditional means at most
   μ, so the estimate for the event 𝒯 is unchanged.
3. Step 1 is deterministic and unchanged.
4. Claim Q(k) is now stated as follows. Let ℐ be some of the variables ξ_i, let z₁, …, z_k be the sets
   P_i of k other indices, and let A₁, …, A_k be sets determined by ℐ. Then, conditionally on every value
   of ℐ, the conditions (G_s), s ≤ k, hold together with probability at most k!·κ^k. For k = 1 this is
   (S3′) for C = A₁, averaged over the variables that are not in ℐ. For k ≥ 2, as before, some s ≤ k has
   F_s = {|z_s ∩ A_k| > η₂|A_k|} with |A_k| ≥ m⋆, and Pr(F_s | ℐ) ≤ κ by (S3′), averaged over the other
   variables. Conditionally on ℐ and on the variable of z_s, the sets A_{s′} ∖ z_s are determined, so the
   claim for k − 1 (with ℐ enlarged by this variable) bounds the remaining conditions by
   (k − 1)!·κ^(k−1). Multiplying and summing over s gives k!·κ^k.

In Step 3 take ℐ = (ξ_i)_{i∉H}. ∎

Two remarks on the use of Lemma K′. The bound does not decrease when n is replaced by a larger number,
so the lemma may be applied to fewer than n sets. If one of the sets is fixed in advance, say P₁ = P with
|P| ≤ η₀N, apply the lemma to the set T ∖ P and the sets P_i ∖ P (i ≥ 2), with a + 1 in place of a; so
(a + r + 2)·η₀ ≤ 1/2 is needed. The hypotheses carry over, because P_i ∩ C is unchanged for C ⊆ T ∖ P. If P
is the value of one of the random sets, (S1′)–(S3′) for the others hold given this value, because they
are assumed given all other variables.

## Remarks

- Two referees noted that the hypotheses on η₀ are stronger than needed: the proofs use only r·η₀ ≤ 1/2
  in Lemma K and (a + r)·η₀ ≤ 1/2 in Lemma K′.
- A third AI agent audited Lemma K and Lemma K′ on 2026-11-28: it reconstructed the proofs and compared
  the inequality with exact probabilities (inclusion–exclusion, no sampling) in about 3.5 million cases:
  block structures, nested halving chains, designs, arbitrary small set systems, independent draws and
  draws without replacement, n up to 40, r up to 3. No violation occurred. The largest ratio of the true
  probability to the bound was 0.22 for r = 0, 0.018 for r = 1 and below 10⁻³ for r ≥ 2.
- If μ < η₂, then by Markov's inequality and (S1) condition (S3) always holds with κ = μ/η₂. Then
  nκ = μn/η₂ ≥ 4μn, which is large in the cases of interest, and the lemma says nothing. The lemma is
  useful only when the vertices that cover a large part of a subset have been removed beforehand, so that
  κ is much smaller than 1/n.
- Lemma D of `STRUCTURED_CASE.md` does not give (S2) and (S3) as it stands. It controls vertices that
  cover more than 80% of a set C, only for |C| ≤ |T|/4, and only among vertices adjacent to less than
  half of T. What is needed is a variant with the threshold η₂ in place of 0.8, valid for every C with
  |C| ≥ m⋆, and with every vertex that covers more than η₀·N excluded. `NOTES.md` lists the ingredients
  of the intended application; the combination is not written.
- The lemma is far from tight in the block examples tested by the referee (the largest ratio of the true
  probability to the bound was about 0.15).
- The sets P₁, …, Pₙ are independent in Lemma K. Lemma K′ above replaces independence by conditional
  bounds. In an application one has to verify (S1′)–(S3′); for random bijections this is done in
  `POLYNOMIAL_BOUND.md`.
