import FormalConjectures.ErdosProblems.«1035»

/-!
# Allocation of cells to the big parts (Claim 2 of `POLYNOMIAL_BOUND.md`)

**This file does not prove Erdős 1035 or Theorem R.** It proves Claim 2 of the human-style proof
of Theorem R (`POLYNOMIAL_BOUND.md`) in an abstract form.

The set `Y` has `c * s` elements (`c` cells of size `s`). The sets `T k` are the big parts; they
are pairwise disjoint, each has at least `s / β` elements, together they have at least half of
`Y`, and at most `σ |Y|` elements lie outside all of them.

## Main result

`exists_allocation`: there are sets `T' k` that partition `Y` and numbers `cnt k` with sum `c`
such that `T' k` has `cnt k * s` elements, at most `β |T k|` elements of `T k` lie outside
`T' k`, and at most `(2 σ + 2 β) |T k|` elements of `T' k` lie outside `T k`. Moreover every
type with `c` elements (the cells) has a partition into sets `Q k` with `cnt k` elements.

The document proves the last bound with `2 σ + 3 β`, by rounding the numbers `Δ N_k / M₁`. Here
the extra cells are distributed greedily, which gives `2 σ + 2 β`.
-/

namespace Erdos1035Attempt

open Finset

section Allocation

/-- Demands `d k` that add up to `|R|` can be met by pairwise disjoint subsets of `R`. -/
theorem exists_disjoint_subsets_card {α K : Type*} [DecidableEq α] [DecidableEq K]
    (I : Finset K) (d : K → ℕ) :
    ∀ R : Finset α, ∑ k ∈ I, d k = R.card →
      ∃ S : K → Finset α, (∀ k ∈ I, S k ⊆ R) ∧ (∀ k ∈ I, (S k).card = d k) ∧
        (∀ k ∈ I, ∀ k' ∈ I, k ≠ k' → Disjoint (S k) (S k')) ∧ I.biUnion S = R := by
  induction I using Finset.induction_on with
  | empty =>
    intro R hR
    rw [Finset.sum_empty] at hR
    refine ⟨fun _ => ∅, by simp, by simp, by simp, ?_⟩
    rw [Finset.biUnion_empty]
    exact (Finset.card_eq_zero.1 hR.symm).symm
  | insert k I' hk ih =>
    intro R hR
    rw [Finset.sum_insert hk] at hR
    obtain ⟨Sk, hSkR, hSkcard⟩ := Finset.exists_subset_card_eq (n := d k) (s := R) (by omega)
    obtain ⟨S', hS'sub, hS'card, hS'disj, hS'union⟩ := ih (R \ Sk) (by
      rw [Finset.card_sdiff_of_subset hSkR]
      omega)
    have hne' : ∀ i ∈ I', i ≠ k := fun i hi h => hk (h ▸ hi)
    refine ⟨Function.update S' k Sk, ?_, ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj'
      · rw [Function.update_self]
        exact hSkR
      · rw [Function.update_of_ne (hne' j hj')]
        exact (hS'sub j hj').trans Finset.sdiff_subset
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj'
      · rw [Function.update_self]
        exact hSkcard
      · rw [Function.update_of_ne (hne' j hj')]
        exact hS'card j hj'
    · intro j hj j' hj' hne
      have hdis : ∀ i ∈ I', Disjoint Sk (S' i) := by
        intro i hi
        rw [Finset.disjoint_left]
        intro x hx hx'
        exact (Finset.mem_sdiff.1 (hS'sub i hi hx')).2 hx
      rcases Finset.mem_insert.1 hj with rfl | hjI
      · rcases Finset.mem_insert.1 hj' with rfl | hj'I
        · exact absurd rfl hne
        · rw [Function.update_self, Function.update_of_ne (hne' j' hj'I)]
          exact hdis j' hj'I
      · rcases Finset.mem_insert.1 hj' with rfl | hj'I
        · rw [Function.update_self, Function.update_of_ne (hne' j hjI)]
          exact (hdis j hjI).symm
        · rw [Function.update_of_ne (hne' j hjI),
            Function.update_of_ne (hne' j' hj'I)]
          exact hS'disj j hjI j' hj'I hne
    · rw [Finset.biUnion_insert, Function.update_self]
      have h1 : I'.biUnion (Function.update S' k Sk) = I'.biUnion S' :=
        Finset.biUnion_congr rfl fun j hj => by
          rw [Function.update_of_ne (hne' j hj)]
      rw [h1, hS'union]
      exact Finset.union_sdiff_of_subset hSkR

/-- A number `Δ` below the sum of the caps is a sum of numbers below the caps. -/
theorem exists_le_sum_eq {K : Type*} [DecidableEq K] (I : Finset K) (cap : K → ℕ) :
    ∀ Δ, Δ ≤ ∑ k ∈ I, cap k → ∃ e : K → ℕ, (∀ k ∈ I, e k ≤ cap k) ∧ ∑ k ∈ I, e k = Δ := by
  induction I using Finset.induction_on with
  | empty =>
    intro Δ hΔ
    rw [Finset.sum_empty] at hΔ
    exact ⟨fun _ => 0, by simp, by simp; omega⟩
  | insert k I' hk ih =>
    intro Δ hΔ
    rw [Finset.sum_insert hk] at hΔ
    obtain ⟨e', he', hsum'⟩ := ih (Δ - min Δ (cap k)) (by omega)
    have hne' : ∀ i ∈ I', i ≠ k := fun i hi h => hk (h ▸ hi)
    refine ⟨Function.update e' k (min Δ (cap k)), ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj'
      · rw [Function.update_self]
        exact min_le_right _ _
      · rw [Function.update_of_ne (hne' j hj')]
        exact he' j hj'
    · rw [Finset.sum_insert hk, Function.update_self]
      have h1 : ∑ j ∈ I', Function.update e' k (min Δ (cap k)) j = ∑ j ∈ I', e' j :=
        Finset.sum_congr rfl fun j hj => by
          rw [Function.update_of_ne (hne' j hj)]
      rw [h1, hsum']
      omega

variable {Y K : Type*} [Fintype Y] [DecidableEq Y] [Fintype K] [DecidableEq K]

/-- **Claim 2.** The big parts `T k` can be changed a little into sets `T' k` that partition
`Y` and whose sizes are multiples of the size `s` of a cell. -/
theorem exists_allocation (T : K → Finset Y) (hT : ∀ k k', k ≠ k' → Disjoint (T k) (T k'))
    (s c : ℕ) (hs : 0 < s) (hY : Fintype.card Y = c * s) (σ β : ℝ) (hσ : 0 ≤ σ) (hβ : 0 ≤ β)
    (hsmall : ((univ \ univ.biUnion T).card : ℝ) ≤ σ * Fintype.card Y)
    (hbig : ∀ k, (s : ℝ) ≤ β * (T k).card)
    (hhalf : (Fintype.card Y : ℝ) ≤ 2 * ∑ k, ((T k).card : ℝ)) :
    ∃ (T' : K → Finset Y) (cnt : K → ℕ),
      (∀ k k', k ≠ k' → Disjoint (T' k) (T' k')) ∧ univ.biUnion T' = univ ∧
      (∀ k, (T' k).card = cnt k * s) ∧ ∑ k, cnt k = c ∧
      (∀ k, ((T k \ T' k).card : ℝ) ≤ β * (T k).card) ∧
      (∀ k, ((T' k \ T k).card : ℝ) ≤ (2 * σ + 2 * β) * (T k).card) := by
  classical
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  -- sizes
  have hsumN : ∑ k, (T k).card = (univ.biUnion T).card :=
    (Finset.card_biUnion (fun k _ k' _ hne => hT k k' hne)).symm
  have hsplitY : (univ \ univ.biUnion T).card + ∑ k, (T k).card = Fintype.card Y := by
    rw [hsumN, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have := Finset.card_le_univ (univ.biUnion T)
    omega
  have hdm : ∀ k, (T k).card / s * s + (T k).card % s = (T k).card := fun k => by
    rw [mul_comm]
    exact Nat.div_add_mod _ _
  have hr : ∀ k, (T k).card % s < s := fun k => Nat.mod_lt _ hs
  -- the sum of the floors is at most `c`
  have hsumf : (∑ k, (T k).card / s) * s + ∑ k, (T k).card % s = ∑ k, (T k).card := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => hdm k
  have hfle : ∑ k, (T k).card / s ≤ c := by
    have h1 : (∑ k, (T k).card / s) * s ≤ c * s := by omega
    exact Nat.le_of_mul_le_mul_right h1 hs
  -- the caps
  have hcap0 : ∀ k, (0 : ℝ) ≤ (2 * σ + 2 * β) * (T k).card / s := fun k => by positivity
  have hcapsum : c - ∑ k, (T k).card / s ≤ ∑ k, ⌊(2 * σ + 2 * β) * (T k).card / s⌋₊ := by
    have h1 : ((c - ∑ k, (T k).card / s : ℕ) : ℝ) * s =
        ((univ \ univ.biUnion T).card : ℝ) + ∑ k, (((T k).card % s : ℕ) : ℝ) := by
      have h2 : (c - ∑ k, (T k).card / s) * s =
          (univ \ univ.biUnion T).card + ∑ k, (T k).card % s := by
        rw [Nat.sub_mul]
        omega
      exact_mod_cast h2
    have h3 : ∑ k, (((T k).card % s : ℕ) : ℝ) ≤ Fintype.card K * (s : ℝ) := by
      calc ∑ k, (((T k).card % s : ℕ) : ℝ) ≤ ∑ _k : K, (s : ℝ) :=
            Finset.sum_le_sum fun k _ => by exact_mod_cast (hr k).le
        _ = Fintype.card K * (s : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h4 : ∑ k, ((2 * σ + 2 * β) * ((T k).card : ℝ) - s) ≤
        ∑ k, ((⌊(2 * σ + 2 * β) * (T k).card / s⌋₊ : ℕ) : ℝ) * s := by
      refine Finset.sum_le_sum fun k _ => ?_
      have h5 := Nat.lt_floor_add_one ((2 * σ + 2 * β) * ((T k).card : ℝ) / s)
      rw [div_lt_iff₀ hs'] at h5
      linarith
    have h6 : ∑ k, ((2 * σ + 2 * β) * ((T k).card : ℝ) - s) =
        (2 * σ + 2 * β) * ∑ k, ((T k).card : ℝ) - Fintype.card K * (s : ℝ) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    have h7 : Fintype.card K * (s : ℝ) ≤ β * ∑ k, ((T k).card : ℝ) := by
      rw [Finset.mul_sum]
      calc Fintype.card K * (s : ℝ) = ∑ _k : K, (s : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ∑ k, β * ((T k).card : ℝ) := Finset.sum_le_sum fun k _ => hbig k
    have h8 : σ * Fintype.card Y ≤ 2 * σ * ∑ k, ((T k).card : ℝ) := by nlinarith
    have h9 : ((c - ∑ k, (T k).card / s : ℕ) : ℝ) * s ≤
        (∑ k, ((⌊(2 * σ + 2 * β) * (T k).card / s⌋₊ : ℕ) : ℝ)) * s := by
      rw [Finset.sum_mul]
      nlinarith
    have h10 : ((c - ∑ k, (T k).card / s : ℕ) : ℝ) ≤
        ∑ k, ((⌊(2 * σ + 2 * β) * (T k).card / s⌋₊ : ℕ) : ℝ) :=
      le_of_mul_le_mul_right h9 hs'
    exact_mod_cast h10
  obtain ⟨e, hecap, hesum⟩ := exists_le_sum_eq (univ : Finset K)
    (fun k => ⌊(2 * σ + 2 * β) * (T k).card / s⌋₊) (c - ∑ k, (T k).card / s) hcapsum
  have hcnt : ∑ k, ((T k).card / s + e k) = c := by
    rw [Finset.sum_add_distrib, hesum]
    omega
  -- shrink the parts that are too big
  have hminle : ∀ k, min (T k).card (((T k).card / s + e k) * s) ≤ (T k).card :=
    fun k => min_le_left _ _
  choose Tm hTmsub hTmcard using fun k =>
    Finset.exists_subset_card_eq (n := min (T k).card (((T k).card / s + e k) * s))
      (s := T k) (hminle k)
  have hTmdisj : ∀ k k', k ≠ k' → Disjoint (Tm k) (Tm k') := fun k k' hne =>
    Finset.disjoint_of_subset_left (hTmsub k)
      (Finset.disjoint_of_subset_right (hTmsub k') (hT k k' hne))
  -- the pool and the demands
  have hpool : ∑ k, (((T k).card / s + e k) * s - min (T k).card (((T k).card / s + e k) * s)) =
      (univ \ univ.biUnion Tm).card := by
    have h1 : (univ.biUnion Tm).card = ∑ k, min (T k).card (((T k).card / s + e k) * s) := by
      rw [Finset.card_biUnion (fun k _ k' _ hne => hTmdisj k k' hne)]
      exact Finset.sum_congr rfl fun k _ => hTmcard k
    have h2 : ∑ k, (((T k).card / s + e k) * s -
        min (T k).card (((T k).card / s + e k) * s)) +
        ∑ k, min (T k).card (((T k).card / s + e k) * s) = c * s := by
      rw [← Finset.sum_add_distrib, ← hcnt, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := min_le_right (T k).card (((T k).card / s + e k) * s)
      omega
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h1, hY]
    omega
  obtain ⟨S, hSsub, hScard, hSdisj, hSunion⟩ := exists_disjoint_subsets_card (univ : Finset K)
    (fun k => ((T k).card / s + e k) * s - min (T k).card (((T k).card / s + e k) * s))
    (univ \ univ.biUnion Tm) hpool
  have hSTm : ∀ k k', Disjoint (Tm k) (S k') := by
    intro k k'
    rw [Finset.disjoint_left]
    intro y hy hy'
    exact (Finset.mem_sdiff.1 (hSsub k' (Finset.mem_univ _) hy')).2
      (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, hy⟩)
  refine ⟨fun k => Tm k ∪ S k, fun k => (T k).card / s + e k, ?_, ?_, ?_, hcnt, ?_, ?_⟩
  · -- pairwise disjoint
    intro k k' hne
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hTmdisj k k' hne, hSTm k k'⟩, (hSTm k' k).symm,
      hSdisj k (Finset.mem_univ _) k' (Finset.mem_univ _) hne⟩
  · -- the union is everything
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, iff_true]
    by_cases hy : y ∈ univ.biUnion Tm
    · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hy
      exact ⟨k, Or.inl hk⟩
    · have hyR : y ∈ univ \ univ.biUnion Tm := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hy⟩
      rw [← hSunion] at hyR
      obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hyR
      exact ⟨k, Or.inr hk⟩
  · -- the sizes
    intro k
    show (Tm k ∪ S k).card = ((T k).card / s + e k) * s
    rw [Finset.card_union_of_disjoint (hSTm k k), hTmcard k, hScard k (Finset.mem_univ _)]
    have := min_le_right (T k).card (((T k).card / s + e k) * s)
    omega
  · -- few vertices of `T k` are lost
    intro k
    have h1 : T k \ (Tm k ∪ S k) ⊆ T k \ Tm k :=
      Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left
    have h2 : (T k \ Tm k).card ≤ s := by
      rw [Finset.card_sdiff_of_subset (hTmsub k), hTmcard k]
      have h3 := hdm k
      have h4 := hr k
      have h5 : (T k).card / s * s ≤ ((T k).card / s + e k) * s :=
        Nat.mul_le_mul_right s (Nat.le_add_right _ _)
      omega
    have h6 : ((T k \ (Tm k ∪ S k)).card : ℝ) ≤ s := by
      exact_mod_cast (Finset.card_le_card h1).trans h2
    exact h6.trans (hbig k)
  · -- few vertices are added
    intro k
    have h1 : (Tm k ∪ S k) \ T k ⊆ S k := by
      intro y hy
      rw [Finset.mem_sdiff, Finset.mem_union] at hy
      rcases hy.1 with h | h
      · exact absurd (hTmsub k h) hy.2
      · exact h
    have h2 : (S k).card ≤ e k * s := by
      rw [hScard k (Finset.mem_univ _)]
      have h3 := hdm k
      have h4 : ((T k).card / s + e k) * s = (T k).card / s * s + e k * s := Nat.add_mul _ _ _
      omega
    have h5 : ((e k * s : ℕ) : ℝ) ≤ (2 * σ + 2 * β) * (T k).card := by
      have h6 : (e k : ℝ) ≤ (2 * σ + 2 * β) * (T k).card / s :=
        le_trans (by exact_mod_cast hecap k (Finset.mem_univ _)) (Nat.floor_le (hcap0 k))
      rw [le_div_iff₀ hs'] at h6
      exact_mod_cast h6
    have h7 : (((Tm k ∪ S k) \ T k).card : ℝ) ≤ ((e k * s : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_le_card h1).trans h2
    exact h7.trans h5

/-- A type with `∑ cnt k` elements has a partition into sets with `cnt k` elements. -/
theorem exists_partition_card {Q : Type*} [Fintype Q] [DecidableEq Q] (cnt : K → ℕ)
    (h : ∑ k, cnt k = Fintype.card Q) :
    ∃ P : K → Finset Q, (∀ k k', k ≠ k' → Disjoint (P k) (P k')) ∧ univ.biUnion P = univ ∧
      ∀ k, (P k).card = cnt k := by
  obtain ⟨P, -, hPcard, hPdisj, hPunion⟩ := exists_disjoint_subsets_card (univ : Finset K) cnt
    (univ : Finset Q) (by rw [Finset.card_univ]; exact h)
  exact ⟨P, fun k k' hne => hPdisj k (Finset.mem_univ _) k' (Finset.mem_univ _) hne, hPunion,
    fun k => hPcard k (Finset.mem_univ _)⟩

end Allocation

end Erdos1035Attempt

#print axioms Erdos1035Attempt.exists_disjoint_subsets_card
#print axioms Erdos1035Attempt.exists_allocation
#print axioms Erdos1035Attempt.exists_partition_card
