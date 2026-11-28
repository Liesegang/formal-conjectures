import E1035.KillCounting
import E1035.ColoredBijections
import E1035.Decomposition
import E1035.Cube

/-!
# Theorem R, Step 4: the estimates for one place

This is a part of the assembly of Theorem R (`POLYNOMIAL_BOUND.md`). It is not checked on its
own: it imports files of this folder that are compiled separately. See `README.md`.

The first section transfers Lemma K′ (`KillCounting.lean`) to the values of a uniformly random
colour-respecting bijection at `n` places. The second section applies it to the labellings of the
cube: this is Claim 5.
-/

namespace Erdos1035Attempt

open Finset

section ValuesAtPlaces

/-- The vertices of colour `c`. -/
def colorClass {V C : Type*} [Fintype V] [DecidableEq C] (cV : V → C) (c : C) : Finset V :=
  univ.filter (fun x => cV x = c)

theorem mem_colorClass {V C : Type*} [Fintype V] [DecidableEq C] {cV : V → C} {c : C} {x : V} :
    x ∈ colorClass cV c ↔ cV x = c := by
  simp [colorClass]

/-- The number of the colour-respecting bijections whose values at the places `e i` lie in a set
`B` of tuples is proportional to the number of the valid tuples in `B`. -/
theorem exists_card_filter_evalAt_eq {U V C ι : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] [DecidableEq C] [DecidableEq ι] [Fintype ι] (cU : U → C) (cV : V → C)
    (e : ι → U) (he : Function.Injective e) (hne : (coloredBij cU cV).Nonempty) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ B : Finset (ι → V),
      (((coloredBij cU cV).filter (fun σ => (fun i => σ (e i)) ∈ B)).card : ℝ) =
        ρ * (B ∩ validTuples cU cV e).card := by
  obtain ⟨σ₀, hσ₀⟩ := hne
  have hvpos : (0 : ℝ) < (validTuples cU cV e).card := by
    exact_mod_cast Finset.card_pos.2 ⟨_, evalAt_mem_validTuples cU cV e he hσ₀⟩
  have hcpos : (0 : ℝ) < (coloredBij cU cV).card := by
    exact_mod_cast Finset.card_pos.2 ⟨σ₀, hσ₀⟩
  refine ⟨(coloredBij cU cV).card / (validTuples cU cV e).card, div_pos hcpos hvpos, fun B => ?_⟩
  have h := card_filter_evalAt_mul cU cV e he B
  have h' : (((coloredBij cU cV).filter (fun σ => (fun i => σ (e i)) ∈ B)).card : ℝ) *
      (validTuples cU cV e).card = (B ∩ validTuples cU cV e).card * (coloredBij cU cV).card := by
    exact_mod_cast h
  rw [div_mul_eq_mul_div, eq_div_iff hvpos.ne', h']
  ring

/-- The colour-respecting bijections are proportional to the valid tuples. -/
theorem card_coloredBij_eq_of_evalAt {U V C ι : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] [DecidableEq C] [DecidableEq ι] [Fintype ι] (cU : U → C) (cV : V → C)
    (e : ι → U) (he : Function.Injective e) (ρ : ℝ)
    (hρeq : ∀ B : Finset (ι → V),
      (((coloredBij cU cV).filter (fun σ => (fun i => σ (e i)) ∈ B)).card : ℝ) =
        ρ * (B ∩ validTuples cU cV e).card) :
    ((coloredBij cU cV).card : ℝ) = ρ * (validTuples cU cV e).card := by
  have h := hρeq (validTuples cU cV e)
  rw [Finset.inter_self, Finset.filter_true_of_mem
    (fun σ hσ => evalAt_mem_validTuples cU cV e he hσ)] at h
  exact h

/-- A coordinate of a valid tuple takes values of the colour of its place. -/
theorem fiber_validTuples_subset {U V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    {n : ℕ} (cU : U → C) (cV : V → C) (e : Fin n → U) {t : Fin n → V}
    (ht : t ∈ validTuples cU cV e) (i : Fin n) :
    fiber (validTuples cU cV e) i t ⊆ colorClass cV (cU (e i)) := by
  intro x hx
  rw [mem_fiber, update_mem_validTuples_iff cU cV e ht] at hx
  exact mem_colorClass.2 hx.1

/-- A coordinate of a valid tuple can take all values of the colour of its place except the
values of the other `n - 1` coordinates. -/
theorem card_colorClass_le_card_fiber_add {U V C : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq C] {n : ℕ} (cU : U → C) (cV : V → C) (e : Fin n → U) {t : Fin n → V}
    (ht : t ∈ validTuples cU cV e) (i : Fin n) :
    (colorClass cV (cU (e i))).card ≤ (fiber (validTuples cU cV e) i t).card + (n - 1) := by
  have hsub : colorClass cV (cU (e i)) \ (univ.erase i).image t ⊆
      fiber (validTuples cU cV e) i t := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    rw [mem_fiber, update_mem_validTuples_iff cU cV e ht]
    refine ⟨mem_colorClass.1 hx.1, fun j hj hjx => hx.2 ?_⟩
    exact Finset.mem_image.2 ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩, hjx⟩
  have h1 : ((univ.erase i).image t).card ≤ n - 1 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have h2 := Finset.le_card_sdiff ((univ.erase i).image t) (colorClass cV (cU (e i)))
  have h3 := Finset.card_le_card hsub
  omega

open scoped Classical in
/-- **Lemma K′ for valid tuples.** Let `S` be a set of valid tuples in which every coordinate
outside `I₀` is free: it can take every value that keeps the tuple valid. Assume that the colour
classes of the free coordinates have at least `s₀ + n - 1` vertices and satisfy the conditions of
Lemma K′ with `s₀` as the size of a fibre. Then the conclusion of Lemma K′ holds for the sets
`P (w i)` of the free coordinates. -/
theorem card_validTuples_few_free_le {U V C Y : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq C] [DecidableEq Y] {n : ℕ} (hn : 1 ≤ n) (cU : U → C) (cV : V → C)
    (e : Fin n → U) (r : ℕ) (S : Finset (Fin n → V)) (hS : S ⊆ validTuples cU cV e)
    (I₀ : Finset (Fin n))
    (hfree : ∀ i ∉ I₀, ∀ w ∈ S, ∀ x, Function.update w i x ∈ validTuples cU cV e →
      Function.update w i x ∈ S)
    (P : V → Finset Y) (A : Finset Y) (N μ κ β η₂ t s₀ : ℝ)
    (hN : 0 < N) (hμ : 0 < μ) (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (hη₂ : 0 ≤ η₂) (hη₂' : η₂ ≤ 1 / 4)
    (hη₂r : 2 * ((r : ℝ) + 1) * η₂ ≤ 1) (ht : μ * n ≤ t)
    (hpool : ∀ i ∉ I₀, s₀ + (n - 1 : ℕ) ≤ ((colorClass cV (cU (e i))).card : ℝ))
    (hA : N / 2 + r * β ≤ A.card)
    (hU1 : ∀ i ∉ I₀, ∀ y ∈ A,
      (((colorClass cV (cU (e i))).filter (fun x => y ∈ P x)).card : ℝ) ≤ μ * s₀)
    (hU2 : ∀ i ∉ I₀, ∀ x ∈ colorClass cV (cU (e i)), ((P x ∩ A).card : ℝ) ≤ β)
    (hU3 : ∀ i ∉ I₀, ∀ C ⊆ A, N / 2 * Real.exp (-1.39 * t) ≤ (C.card : ℝ) →
      (((colorClass cV (cU (e i))).filter
        (fun x => η₂ * C.card < ((P x ∩ C).card : ℝ))).card : ℝ) ≤ κ * s₀) :
    ((S.filter (fun w => ((A \ univ.biUnion
        (fun i => if i ∈ I₀ then (∅ : Finset Y) else P (w i))).card : ℝ) <
        N / 2 * Real.exp (-1.39 * t))).card : ℝ) ≤
      ((n * κ) ^ (r + 1) + (r + 1) * n ^ r * (Real.exp 1 * μ * n / t) ^ t) * S.card := by
  have hfibsub : ∀ i, ∀ w ∈ S, fiber S i w ⊆ colorClass cV (cU (e i)) := by
    intro i w hw x hx
    rw [mem_fiber] at hx
    exact mem_colorClass.2 ((update_mem_validTuples_iff cU cV e (hS hw) i x).1 (hS hx)).1
  have hfibcard : ∀ i ∉ I₀, ∀ w ∈ S, s₀ ≤ ((fiber S i w).card : ℝ) := by
    intro i hi w hw
    have h1 := card_colorClass_le_card_fiber_add cU cV e (hS hw) i
    have h2 : fiber (validTuples cU cV e) i w ⊆ fiber S i w := by
      intro x hx
      rw [mem_fiber] at hx ⊢
      exact hfree i hi w hw x hx
    have h3 := Finset.card_le_card h2
    have h4 : ((colorClass cV (cU (e i))).card : ℝ) ≤ (fiber S i w).card + (n - 1 : ℕ) := by
      exact_mod_cast h1.trans (Nat.add_le_add_right h3 _)
    have h5 := hpool i hi
    linarith
  refine card_few_survivors_le hn r S (fun i x => if i ∈ I₀ then (∅ : Finset Y) else P x) A
    N μ κ β η₂ t hN hμ hκ hη₂ hη₂' hη₂r ht hA ?_ ?_ ?_
  · intro i w hw y hy
    show (((fiber S i w).filter
      (fun x => y ∈ (if i ∈ I₀ then (∅ : Finset Y) else P x))).card : ℝ) ≤ μ * (fiber S i w).card
    by_cases hi : i ∈ I₀
    · have hempty : (fiber S i w).filter
          (fun x => y ∈ (if i ∈ I₀ then (∅ : Finset Y) else P x)) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun x _ => ?_
        rw [if_pos hi]
        exact Finset.notMem_empty y
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
    · have heq : (fiber S i w).filter
          (fun x => y ∈ (if i ∈ I₀ then (∅ : Finset Y) else P x)) =
          (fiber S i w).filter (fun x => y ∈ P x) := by
        refine Finset.filter_congr fun x _ => ?_
        rw [if_neg hi]
      rw [heq]
      calc (((fiber S i w).filter (fun x => y ∈ P x)).card : ℝ)
          ≤ ((colorClass cV (cU (e i))).filter (fun x => y ∈ P x)).card := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (hfibsub i w hw))
        _ ≤ μ * s₀ := hU1 i hi y hy
        _ ≤ μ * (fiber S i w).card := mul_le_mul_of_nonneg_left (hfibcard i hi w hw) hμ.le
  · intro i w hw
    show (((if i ∈ I₀ then (∅ : Finset Y) else P (w i)) ∩ A).card : ℝ) ≤ β
    by_cases hi : i ∈ I₀
    · rw [if_pos hi, Finset.empty_inter, Finset.card_empty, Nat.cast_zero]
      exact hβ
    · rw [if_neg hi]
      exact hU2 i hi (w i) (mem_colorClass.2 ((mem_validTuples.1 (hS hw)).2 i))
  · intro i w hw C hC hCcard
    show (((fiber S i w).filter (fun x => η₂ * C.card <
      (((if i ∈ I₀ then (∅ : Finset Y) else P x) ∩ C).card : ℝ))).card : ℝ) ≤
        κ * (fiber S i w).card
    by_cases hi : i ∈ I₀
    · have hempty : (fiber S i w).filter (fun x => η₂ * C.card <
          (((if i ∈ I₀ then (∅ : Finset Y) else P x) ∩ C).card : ℝ)) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun x _ => ?_
        rw [if_pos hi, Finset.empty_inter, Finset.card_empty, Nat.cast_zero, not_lt]
        positivity
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
    · have heq : (fiber S i w).filter (fun x => η₂ * C.card <
          (((if i ∈ I₀ then (∅ : Finset Y) else P x) ∩ C).card : ℝ)) =
          (fiber S i w).filter (fun x => η₂ * C.card < ((P x ∩ C).card : ℝ)) := by
        refine Finset.filter_congr fun x _ => ?_
        rw [if_neg hi]
      rw [heq]
      calc (((fiber S i w).filter
            (fun x => η₂ * C.card < ((P x ∩ C).card : ℝ))).card : ℝ)
          ≤ ((colorClass cV (cU (e i))).filter
            (fun x => η₂ * C.card < ((P x ∩ C).card : ℝ))).card := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (hfibsub i w hw))
        _ ≤ κ * s₀ := hU3 i hi C hC hCcard
        _ ≤ κ * (fiber S i w).card := mul_le_mul_of_nonneg_left (hfibcard i hi w hw) hκ

open scoped Classical in
/-- **Lemma K′ for a random colour-respecting bijection.** Let `e` list `n` places. Assume that
the colour classes of these places have at least `s₀ + n - 1` vertices and satisfy the conditions
of Lemma K′ with `s₀` as the size of a fibre. Then for at most the proportion
`(n κ) ^ (r + 1) + (r + 1) n ^ r (e μ n / t) ^ t` of the colour-respecting bijections `σ`, fewer
than `N / 2 * exp (-1.39 t)` elements of `A` lie outside all sets `P (σ (e i))`. -/
theorem card_coloredBij_few_free_le {U V C Y : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] [DecidableEq C] [DecidableEq Y] {n : ℕ} (hn : 1 ≤ n) (cU : U → C)
    (cV : V → C) (e : Fin n → U) (he : Function.Injective e)
    (hne : (coloredBij cU cV).Nonempty) (r : ℕ) (P : V → Finset Y) (A : Finset Y)
    (N μ κ β η₂ t s₀ : ℝ) (hN : 0 < N) (hμ : 0 < μ) (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (hη₂ : 0 ≤ η₂)
    (hη₂' : η₂ ≤ 1 / 4) (hη₂r : 2 * ((r : ℝ) + 1) * η₂ ≤ 1) (ht : μ * n ≤ t)
    (hpool : ∀ i, s₀ + (n - 1 : ℕ) ≤ ((colorClass cV (cU (e i))).card : ℝ))
    (hA : N / 2 + r * β ≤ A.card)
    (hU1 : ∀ i, ∀ y ∈ A,
      (((colorClass cV (cU (e i))).filter (fun x => y ∈ P x)).card : ℝ) ≤ μ * s₀)
    (hU2 : ∀ i, ∀ x ∈ colorClass cV (cU (e i)), ((P x ∩ A).card : ℝ) ≤ β)
    (hU3 : ∀ i, ∀ C ⊆ A, N / 2 * Real.exp (-1.39 * t) ≤ (C.card : ℝ) →
      (((colorClass cV (cU (e i))).filter
        (fun x => η₂ * C.card < ((P x ∩ C).card : ℝ))).card : ℝ) ≤ κ * s₀) :
    (((coloredBij cU cV).filter (fun σ =>
        ((A \ univ.biUnion (fun i => P (σ (e i)))).card : ℝ) <
          N / 2 * Real.exp (-1.39 * t))).card : ℝ) ≤
      ((n * κ) ^ (r + 1) + (r + 1) * n ^ r * (Real.exp 1 * μ * n / t) ^ t) *
        (coloredBij cU cV).card := by
  obtain ⟨ρ, hρ, hρeq⟩ := exists_card_filter_evalAt_eq cU cV e he hne
  have hcB := card_coloredBij_eq_of_evalAt cU cV e he ρ hρeq
  have hkill := card_validTuples_few_free_le hn cU cV e r (validTuples cU cV e)
    (Finset.Subset.refl _) ∅ (fun i _ w _ x hx => hx) P A N μ κ β η₂ t s₀ hN hμ hκ hβ hη₂ hη₂'
    hη₂r ht (fun i _ => hpool i) hA (fun i _ => hU1 i) (fun i _ => hU2 i) (fun i _ => hU3 i)
  have h1 : (coloredBij cU cV).filter (fun σ =>
      ((A \ univ.biUnion (fun i => P (σ (e i)))).card : ℝ) < N / 2 * Real.exp (-1.39 * t)) =
      (coloredBij cU cV).filter (fun σ => (fun i => σ (e i)) ∈
        (validTuples cU cV e).filter (fun w => ((A \ univ.biUnion
          (fun i => if i ∈ (∅ : Finset (Fin n)) then (∅ : Finset Y) else P (w i))).card : ℝ) <
          N / 2 * Real.exp (-1.39 * t))) := by
    refine Finset.filter_congr fun σ hσ => ?_
    rw [Finset.mem_filter]
    simp only [Finset.notMem_empty, if_false]
    exact ⟨fun h => ⟨evalAt_mem_validTuples cU cV e he hσ, h⟩, fun h => h.2⟩
  rw [h1, hρeq, hcB, Finset.inter_eq_left.2 (Finset.filter_subset _ _)]
  calc ρ * (((validTuples cU cV e).filter (fun w => ((A \ univ.biUnion
          (fun i => if i ∈ (∅ : Finset (Fin n)) then (∅ : Finset Y) else P (w i))).card : ℝ) <
          N / 2 * Real.exp (-1.39 * t))).card : ℝ)
      ≤ ρ * (((n * κ) ^ (r + 1) + (r + 1) * n ^ r * (Real.exp 1 * μ * n / t) ^ t) *
          (validTuples cU cV e).card) := mul_le_mul_of_nonneg_left hkill hρ.le
    _ = ((n * κ) ^ (r + 1) + (r + 1) * n ^ r * (Real.exp 1 * μ * n / t) ^ t) *
          (ρ * (validTuples cU cV e).card) := by ring

open scoped Classical in
/-- **Lemma K′ for a random colour-respecting bijection with one value fixed.** The bound of
`card_coloredBij_few_free_le` holds among the bijections that map the place `e i₀` to `x₀`, when
`A` keeps at least `N / 2` elements after `r + 1` of the sets are removed. -/
theorem card_coloredBij_few_free_le_of_apply_eq {U V C Y : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] [DecidableEq C] [DecidableEq Y] {n : ℕ} (hn : 1 ≤ n)
    (cU : U → C) (cV : V → C) (e : Fin n → U) (he : Function.Injective e)
    (hne : (coloredBij cU cV).Nonempty) (r : ℕ) (P : V → Finset Y) (A : Finset Y)
    (N μ κ β η₂ t s₀ : ℝ) (hN : 0 < N) (hμ : 0 < μ) (hκ : 0 ≤ κ) (hη₂ : 0 ≤ η₂)
    (hη₂' : η₂ ≤ 1 / 4) (hη₂r : 2 * ((r : ℝ) + 1) * η₂ ≤ 1) (ht : μ * n ≤ t)
    (hpool : ∀ i, s₀ + (n - 1 : ℕ) ≤ ((colorClass cV (cU (e i))).card : ℝ))
    (i₀ : Fin n) (x₀ : V) (hA : N / 2 + (r + 1) * β ≤ A.card)
    (hU1 : ∀ i, ∀ y ∈ A,
      (((colorClass cV (cU (e i))).filter (fun x => y ∈ P x)).card : ℝ) ≤ μ * s₀)
    (hU2 : ∀ i, ∀ x ∈ colorClass cV (cU (e i)), ((P x ∩ A).card : ℝ) ≤ β)
    (hU3 : ∀ i, ∀ C ⊆ A, N / 2 * Real.exp (-1.39 * t) ≤ (C.card : ℝ) →
      (((colorClass cV (cU (e i))).filter
        (fun x => η₂ * C.card < ((P x ∩ C).card : ℝ))).card : ℝ) ≤ κ * s₀) :
    (((coloredBij cU cV).filter (fun σ => σ (e i₀) = x₀ ∧
        ((A \ univ.biUnion (fun i => P (σ (e i)))).card : ℝ) <
          N / 2 * Real.exp (-1.39 * t))).card : ℝ) ≤
      ((n * κ) ^ (r + 1) + (r + 1) * n ^ r * (Real.exp 1 * μ * n / t) ^ t) *
        ((coloredBij cU cV).filter (fun σ => σ (e i₀) = x₀)).card := by
  obtain ⟨ρ, hρ, hρeq⟩ := exists_card_filter_evalAt_eq cU cV e he hne
  have hSsub : (validTuples cU cV e).filter (fun w => w i₀ = x₀) ⊆ validTuples cU cV e :=
    Finset.filter_subset _ _
  have h1 : (coloredBij cU cV).filter (fun σ => σ (e i₀) = x₀ ∧
      ((A \ univ.biUnion (fun i => P (σ (e i)))).card : ℝ) < N / 2 * Real.exp (-1.39 * t)) =
      (coloredBij cU cV).filter (fun σ => (fun i => σ (e i)) ∈
        ((validTuples cU cV e).filter (fun w => w i₀ = x₀)).filter (fun w =>
          ((A \ univ.biUnion (fun i => P (w i))).card : ℝ) <
            N / 2 * Real.exp (-1.39 * t))) := by
    refine Finset.filter_congr fun σ hσ => ?_
    rw [Finset.mem_filter, Finset.mem_filter]
    exact ⟨fun h => ⟨⟨evalAt_mem_validTuples cU cV e he hσ, h.1⟩, h.2⟩,
      fun h => ⟨h.1.2, h.2⟩⟩
  have h2 : (coloredBij cU cV).filter (fun σ => σ (e i₀) = x₀) =
      (coloredBij cU cV).filter (fun σ => (fun i => σ (e i)) ∈
        (validTuples cU cV e).filter (fun w => w i₀ = x₀)) := by
    refine Finset.filter_congr fun σ hσ => ?_
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨evalAt_mem_validTuples cU cV e he hσ, h⟩, fun h => h.2⟩
  rw [h1, h2, hρeq, hρeq, Finset.inter_eq_left.2 ((Finset.filter_subset _ _).trans hSsub),
    Finset.inter_eq_left.2 hSsub]
  have hkill : ((((validTuples cU cV e).filter (fun w => w i₀ = x₀)).filter (fun w =>
      ((A \ univ.biUnion (fun i => P (w i))).card : ℝ) <
        N / 2 * Real.exp (-1.39 * t))).card : ℝ) ≤
      ((n * κ) ^ (r + 1) + (r + 1) * n ^ r * (Real.exp 1 * μ * n / t) ^ t) *
        ((validTuples cU cV e).filter (fun w => w i₀ = x₀)).card := by
    rcases ((validTuples cU cV e).filter (fun w => w i₀ = x₀)).eq_empty_or_nonempty with
      hSe | ⟨w₀, hw₀⟩
    · rw [hSe]
      simp
    · have hw₀' := Finset.mem_filter.1 hw₀
      have hx₀ : x₀ ∈ colorClass cV (cU (e i₀)) := by
        rw [mem_colorClass, ← hw₀'.2]
        exact (mem_validTuples.1 hw₀'.1).2 i₀
      have hPx : ((P x₀ ∩ A).card : ℝ) ≤ β := hU2 i₀ x₀ hx₀
      have hβ0 : 0 ≤ β := le_trans (by positivity) hPx
      have hA' : N / 2 + r * β ≤ ((A \ P x₀).card : ℝ) := by
        have h := Finset.card_sdiff_add_card_inter A (P x₀)
        have h' : ((A \ P x₀).card : ℝ) + (A ∩ P x₀).card = A.card := by exact_mod_cast h
        rw [Finset.inter_comm] at h'
        linarith
      have hk := card_validTuples_few_free_le hn cU cV e r
        ((validTuples cU cV e).filter (fun w => w i₀ = x₀)) hSsub {i₀} ?_ P (A \ P x₀)
        N μ κ β η₂ t s₀ hN hμ hκ hβ0 hη₂ hη₂' hη₂r ht (fun i _ => hpool i) hA' ?_ ?_ ?_
      · have hfe : ((validTuples cU cV e).filter (fun w => w i₀ = x₀)).filter (fun w =>
            ((A \ univ.biUnion (fun i => P (w i))).card : ℝ) <
              N / 2 * Real.exp (-1.39 * t)) =
            ((validTuples cU cV e).filter (fun w => w i₀ = x₀)).filter (fun w =>
              (((A \ P x₀) \ univ.biUnion (fun i => if i ∈ ({i₀} : Finset (Fin n)) then
                (∅ : Finset Y) else P (w i))).card : ℝ) < N / 2 * Real.exp (-1.39 * t)) := by
          refine Finset.filter_congr fun w hw => ?_
          have hw' := (Finset.mem_filter.1 hw).2
          have hset : A \ univ.biUnion (fun i => P (w i)) =
              (A \ P x₀) \ univ.biUnion (fun i => if i ∈ ({i₀} : Finset (Fin n)) then
                (∅ : Finset Y) else P (w i)) := by
            ext y
            simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and,
              not_exists, Finset.mem_singleton]
            constructor
            · rintro ⟨hyA, hall⟩
              refine ⟨⟨hyA, ?_⟩, fun i => ?_⟩
              · rw [← hw']
                exact hall i₀
              · by_cases hi : i = i₀
                · rw [if_pos hi]
                  exact Finset.notMem_empty y
                · rw [if_neg hi]
                  exact hall i
            · rintro ⟨⟨hyA, hyx⟩, hall⟩
              refine ⟨hyA, fun i => ?_⟩
              by_cases hi : i = i₀
              · rw [hi, hw']
                exact hyx
              · have h := hall i
                rw [if_neg hi] at h
                exact h
          rw [hset]
        rw [hfe]
        exact hk
      · intro i hi w hw x hx
        rw [Finset.mem_singleton] at hi
        rw [Finset.mem_filter] at hw ⊢
        refine ⟨hx, ?_⟩
        rw [Function.update_of_ne (Ne.symm hi)]
        exact hw.2
      · intro i _ y hy
        exact hU1 i y (Finset.mem_sdiff.1 hy).1
      · intro i _ x hx
        refine le_trans ?_ (hU2 i x hx)
        exact_mod_cast Finset.card_le_card
          (Finset.inter_subset_inter (Finset.Subset.refl _) Finset.sdiff_subset)
      · intro i _ C hC hCcard
        exact hU3 i C (hC.trans Finset.sdiff_subset) hCcard
  calc ρ * ((((validTuples cU cV e).filter (fun w => w i₀ = x₀)).filter (fun w =>
          ((A \ univ.biUnion (fun i => P (w i))).card : ℝ) <
            N / 2 * Real.exp (-1.39 * t))).card : ℝ)
      ≤ ρ * (((n * κ) ^ (r + 1) + (r + 1) * n ^ r * (Real.exp 1 * μ * n / t) ^ t) *
          ((validTuples cU cV e).filter (fun w => w i₀ = x₀)).card) :=
        mul_le_mul_of_nonneg_left hkill hρ.le
    _ = ((n * κ) ^ (r + 1) + (r + 1) * n ^ r * (Real.exp 1 * μ * n / t) ^ t) *
          (ρ * ((validTuples cU cV e).filter (fun w => w i₀ = x₀)).card) := by ring

/-- **Survival of one element under a random colour-respecting bijection.** If the element `y`
lies in `P x` for at most `μ s₀` vertices `x` of the colour class of every place `e i`, and these
classes have at least `s₀ + n - 1` vertices, then `y` lies outside all sets `P (σ (e i))` for at
least the proportion `(1 - μ) ^ n` of the colour-respecting bijections `σ`. -/
theorem card_coloredBij_forall_notMem_ge {U V C Y : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] [DecidableEq C] [DecidableEq Y] {n : ℕ} (cU : U → C)
    (cV : V → C) (e : Fin n → U) (he : Function.Injective e)
    (hne : (coloredBij cU cV).Nonempty) (P : V → Finset Y) (y : Y) (μ s₀ : ℝ) (hμ : 0 ≤ μ)
    (hμ1 : μ ≤ 1)
    (hpool : ∀ i, s₀ + (n - 1 : ℕ) ≤ ((colorClass cV (cU (e i))).card : ℝ))
    (hU1 : ∀ i, (((colorClass cV (cU (e i))).filter (fun x => y ∈ P x)).card : ℝ) ≤ μ * s₀) :
    (1 - μ) ^ n * (coloredBij cU cV).card ≤
      (((coloredBij cU cV).filter (fun σ => ∀ i, y ∉ P (σ (e i)))).card : ℝ) := by
  obtain ⟨ρ, hρ, hρeq⟩ := exists_card_filter_evalAt_eq cU cV e he hne
  have hcB := card_coloredBij_eq_of_evalAt cU cV e he ρ hρeq
  have hkill : (1 - μ) ^ n * (validTuples cU cV e).card ≤
      (((validTuples cU cV e).filter (fun w => ∀ i, y ∉ P (w i))).card : ℝ) := by
    refine card_forall_notMem_ge (validTuples cU cV e) (fun _ => P) y μ hμ1 ?_
    intro i w hw
    show (((fiber (validTuples cU cV e) i w).filter (fun x => y ∈ P x)).card : ℝ) ≤
      μ * (fiber (validTuples cU cV e) i w).card
    have h1 := card_colorClass_le_card_fiber_add cU cV e hw i
    have h1' : ((colorClass cV (cU (e i))).card : ℝ) ≤
        (fiber (validTuples cU cV e) i w).card + (n - 1 : ℕ) := by exact_mod_cast h1
    have h2 := hpool i
    calc (((fiber (validTuples cU cV e) i w).filter (fun x => y ∈ P x)).card : ℝ)
        ≤ ((colorClass cV (cU (e i))).filter (fun x => y ∈ P x)).card := by
          exact_mod_cast Finset.card_le_card
            (Finset.filter_subset_filter _ (fiber_validTuples_subset cU cV e hw i))
      _ ≤ μ * s₀ := hU1 i
      _ ≤ μ * (fiber (validTuples cU cV e) i w).card :=
          mul_le_mul_of_nonneg_left (by linarith) hμ
  have h1 : (coloredBij cU cV).filter (fun σ => ∀ i, y ∉ P (σ (e i))) =
      (coloredBij cU cV).filter (fun σ => (fun i => σ (e i)) ∈
        (validTuples cU cV e).filter (fun w => ∀ i, y ∉ P (w i))) := by
    refine Finset.filter_congr fun σ hσ => ?_
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨evalAt_mem_validTuples cU cV e he hσ, h⟩, fun h => h.2⟩
  rw [h1, hρeq, hcB, Finset.inter_eq_left.2 (Finset.filter_subset _ _)]
  calc (1 - μ) ^ n * (ρ * (validTuples cU cV e).card)
      = ρ * ((1 - μ) ^ n * (validTuples cU cV e).card) := by ring
    _ ≤ ρ * (((validTuples cU cV e).filter (fun w => ∀ i, y ∉ P (w i))).card : ℝ) :=
        mul_le_mul_of_nonneg_left hkill hρ.le

end ValuesAtPlaces

section PlacesOfCube

variable {m b : ℕ}

/-- The pool of a vertex of `X`: the cell of the place that `F` maps to it. -/
def poolOf (hb : b ≤ m) (F : (Fin m → Bool) ≃ Fin (2 ^ m)) (x : Fin (2 ^ m)) : Fin b → Bool :=
  cellOf hb (F.symm x)

/-- The labellings of the places by the vertices of `X` that map every cell onto its pool. -/
def labellings (hb : b ≤ m) (F : (Fin m → Bool) ≃ Fin (2 ^ m)) :
    Finset ((Fin m → Bool) ≃ Fin (2 ^ m)) :=
  coloredBij (cellOf hb) (poolOf hb F)

theorem mem_labellings {hb : b ≤ m} {F σ : (Fin m → Bool) ≃ Fin (2 ^ m)} :
    σ ∈ labellings hb F ↔ ∀ u, poolOf hb F (σ u) = cellOf hb u :=
  mem_coloredBij

theorem self_mem_labellings (hb : b ≤ m) (F : (Fin m → Bool) ≃ Fin (2 ^ m)) :
    F ∈ labellings hb F := by
  rw [mem_labellings]
  intro u
  rw [poolOf, F.symm_apply_apply]

theorem colorClass_poolOf (hb : b ≤ m) (F : (Fin m → Bool) ≃ Fin (2 ^ m)) (q : Fin b → Bool) :
    colorClass (poolOf hb F) q = (cellSet hb q).image F := by
  ext x
  rw [mem_colorClass, Finset.mem_image]
  constructor
  · intro h
    exact ⟨F.symm x, mem_cellSet.2 h, F.apply_symm_apply x⟩
  · rintro ⟨u, hu, rfl⟩
    rw [poolOf, F.symm_apply_apply]
    exact mem_cellSet.1 hu

theorem card_colorClass_poolOf (hb : b ≤ m) (F : (Fin m → Bool) ≃ Fin (2 ^ m))
    (q : Fin b → Bool) : (colorClass (poolOf hb F) q).card = 2 ^ (m - b) := by
  rw [colorClass_poolOf, Finset.card_image_of_injective _ F.injective, card_cellSet]

/-- The vertices of `A` that are free at the place `w` under the labelling `σ`: the vertices that
are not adjacent in `H` to the label of a place of the closed neighbourhood of `w`. -/
def freeAt (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (σ : (Fin m → Bool) ≃ Fin (2 ^ m))
    (w : Fin m → Bool) (A : Finset (Fin (2 ^ m))) : Finset (Fin (2 ^ m)) :=
  A \ univ.biUnion (fun j => rowSet H (σ (nbhdTuple w j)))

theorem mem_freeAt {H : Finset (Fin (2 ^ m) × Fin (2 ^ m))} {σ : (Fin m → Bool) ≃ Fin (2 ^ m)}
    {w : Fin m → Bool} {A : Finset (Fin (2 ^ m))} {y : Fin (2 ^ m)} :
    y ∈ freeAt H σ w A ↔ y ∈ A ∧ ∀ j, y ∉ rowSet H (σ (nbhdTuple w j)) := by
  simp [freeAt]

/-- The bound of Lemma K′ for `n` places. -/
noncomputable def killBound (n r : ℕ) (μ κ t : ℝ) : ℝ :=
  ((n : ℝ) * κ) ^ (r + 1) + (r + 1) * (n : ℝ) ^ r * (Real.exp 1 * μ * n / t) ^ t

/-- A pool has `2 ^ (m - b)` vertices; the `m + 1` places of a closed neighbourhood use at most
`m` of them besides the value of one place. -/
theorem card_pool_nbhdTuple (hb : b ≤ m) (F : (Fin m → Bool) ≃ Fin (2 ^ m)) (w : Fin m → Bool)
    (j : Fin (m + 1)) :
    (2 : ℝ) ^ (m - b) - m + ((m + 1 - 1 : ℕ) : ℝ) ≤
      ((colorClass (poolOf hb F) (cellOf hb (nbhdTuple w j))).card : ℝ) := by
  rw [card_colorClass_poolOf, Nat.add_sub_cancel]
  push_cast
  linarith

/-- (U1): the neighbourhood `D(y)` contains at most `μ (s - m)` vertices of a pool. -/
theorem card_pool_filter_mem_rowSet_le (hb : b ≤ m) (H : Finset (Fin (2 ^ m) × Fin (2 ^ m)))
    (F : (Fin m → Bool) ≃ Fin (2 ^ m)) (z₁ : ℕ) (μ : ℝ)
    (hz₁ : (z₁ : ℝ) ≤ μ * (2 ^ (m - b) - m))
    (hP1 : ∀ y q, (colSet H y ∩ (cellSet hb q).image F).card < z₁) (q : Fin b → Bool)
    (y : Fin (2 ^ m)) :
    (((colorClass (poolOf hb F) q).filter (fun x => y ∈ rowSet H x)).card : ℝ) ≤
      μ * (2 ^ (m - b) - m) := by
  have h1 : (colorClass (poolOf hb F) q).filter (fun x => y ∈ rowSet H x) =
      colSet H y ∩ (cellSet hb q).image F := by
    rw [colorClass_poolOf]
    ext x
    simp [rowSet, colSet, and_comm]
  rw [h1]
  have h2 : ((colSet H y ∩ (cellSet hb q).image F).card : ℝ) ≤ z₁ := by
    exact_mod_cast (hP1 y q).le
  exact h2.trans hz₁

open scoped Classical in
/-- (U2) and (U3) for the pools of the places of the closed neighbourhood of a place `w` in the
region of a part `T`. -/
theorem pool_conditions (hb : b ≤ m) (H : Finset (Fin (2 ^ m) × Fin (2 ^ m)))
    (F : (Fin m → Bool) ≃ Fin (2 ^ m)) (T ExT : Finset (Fin (2 ^ m)))
    (QT : Finset (Fin b → Bool)) (w : Fin m → Bool) (hw : cellOf hb w ∈ QT)
    (A : Finset (Fin (2 ^ m))) (hAT : A ⊆ T) (N κ κ₁ β η₂ φ t : ℝ)
    (hκ : κ * 2 ^ (m - b) ≤ κ₁ * (2 ^ (m - b) - m))
    (hEx : ∀ u, cellOf hb u ∈ nearCells QT → F u ∉ ExT)
    (hC4 : ∀ q ∈ nearCells QT, ∀ C ⊆ T, φ * T.card ≤ C.card →
      ((((cellSet hb q).image F).filter
        (fun x => η₂ * C.card < ((rowSet H x ∩ C).card : ℝ))).card : ℝ) < κ * 2 ^ (m - b))
    (hβA : ∀ x ∉ ExT, ((rowSet H x ∩ A).card : ℝ) ≤ β)
    (hφ : φ * T.card ≤ N / 2 * Real.exp (-1.39 * t)) :
    (∀ j : Fin (m + 1), ∀ x ∈ colorClass (poolOf hb F) (cellOf hb (nbhdTuple w j)),
      ((rowSet H x ∩ A).card : ℝ) ≤ β) ∧
    (∀ j : Fin (m + 1), ∀ C ⊆ A, N / 2 * Real.exp (-1.39 * t) ≤ (C.card : ℝ) →
      (((colorClass (poolOf hb F) (cellOf hb (nbhdTuple w j))).filter
        (fun x => η₂ * C.card < ((rowSet H x ∩ C).card : ℝ))).card : ℝ) ≤
        κ₁ * (2 ^ (m - b) - m)) := by
  have hnear : ∀ j, cellOf hb (nbhdTuple w j) ∈ nearCells QT := fun j =>
    mem_nearCells.2 ⟨cellOf hb w, hw, card_cellOf_nbhdTuple_ne_le hb w j⟩
  constructor
  · intro j x hx
    refine hβA x ?_
    have hx' : poolOf hb F x = cellOf hb (nbhdTuple w j) := mem_colorClass.1 hx
    have h := hEx (F.symm x) (by
      rw [show cellOf hb (F.symm x) = poolOf hb F x from rfl, hx']
      exact hnear j)
    rwa [F.apply_symm_apply] at h
  · intro j C hC hCcard
    rw [colorClass_poolOf]
    exact (hC4 _ (hnear j) C (hC.trans hAT) (hφ.trans hCcard)).le.trans hκ

open scoped Classical in
/-- **Claim 5, (E1)–(E3).** Let `w` be a place in the region of a part `T` and let `A ⊆ T` keep
at least `N / 2` elements when `r` sets of size at most `β` are removed. Then for at most the
proportion `killBound (m + 1) r μ κ₁ t` of the labellings, fewer than `N / 2 * exp (-1.39 t)`
vertices of `A` are free at `w`. -/
theorem card_labellings_few_free_le (hb : b ≤ m) (H : Finset (Fin (2 ^ m) × Fin (2 ^ m)))
    (F : (Fin m → Bool) ≃ Fin (2 ^ m)) (T ExT : Finset (Fin (2 ^ m)))
    (QT : Finset (Fin b → Bool)) (w : Fin m → Bool) (hw : cellOf hb w ∈ QT) (r z₁ : ℕ)
    (A : Finset (Fin (2 ^ m))) (hAT : A ⊆ T) (N μ κ κ₁ β η₂ φ t : ℝ)
    (hN : 0 < N) (hμ : 0 < μ) (hκ₁ : 0 ≤ κ₁) (hβ : 0 ≤ β) (hη₂ : 0 ≤ η₂) (hη₂' : η₂ ≤ 1 / 4)
    (hη₂r : 2 * ((r : ℝ) + 1) * η₂ ≤ 1) (ht : μ * (m + 1 : ℕ) ≤ t)
    (hz₁ : (z₁ : ℝ) ≤ μ * (2 ^ (m - b) - m))
    (hκ : κ * 2 ^ (m - b) ≤ κ₁ * (2 ^ (m - b) - m))
    (hEx : ∀ u, cellOf hb u ∈ nearCells QT → F u ∉ ExT)
    (hP1 : ∀ y q, (colSet H y ∩ (cellSet hb q).image F).card < z₁)
    (hC4 : ∀ q ∈ nearCells QT, ∀ C ⊆ T, φ * T.card ≤ C.card →
      ((((cellSet hb q).image F).filter
        (fun x => η₂ * C.card < ((rowSet H x ∩ C).card : ℝ))).card : ℝ) < κ * 2 ^ (m - b))
    (hβA : ∀ x ∉ ExT, ((rowSet H x ∩ A).card : ℝ) ≤ β)
    (hφ : φ * T.card ≤ N / 2 * Real.exp (-1.39 * t))
    (hA : N / 2 + r * β ≤ A.card) :
    (((labellings hb F).filter (fun σ => ((freeAt H σ w A).card : ℝ) <
        N / 2 * Real.exp (-1.39 * t))).card : ℝ) ≤
      killBound (m + 1) r μ κ₁ t * (labellings hb F).card := by
  obtain ⟨h2, h3⟩ :=
    pool_conditions hb H F T ExT QT w hw A hAT N κ κ₁ β η₂ φ t hκ hEx hC4 hβA hφ
  unfold labellings freeAt killBound
  exact card_coloredBij_few_free_le (Nat.succ_le_succ (Nat.zero_le m)) (cellOf hb)
    (poolOf hb F) (nbhdTuple w) (nbhdTuple_injective w) ⟨F, self_mem_labellings hb F⟩ r
    (rowSet H) A N μ κ₁ β η₂ t (2 ^ (m - b) - m) hN hμ hκ₁ hβ hη₂ hη₂' hη₂r ht
    (card_pool_nbhdTuple hb F w) hA
    (fun j y _ => card_pool_filter_mem_rowSet_le hb H F z₁ μ hz₁ hP1 _ y) h2 h3

open scoped Classical in
/-- **Claim 5, (E1) with one label fixed.** The bound of `card_labellings_few_free_le` holds
among the labellings that map a given place of the closed neighbourhood of `w` to a given vertex,
when `A` keeps at least `N / 2` elements after `r + 1` sets of size at most `β` are removed. -/
theorem card_labellings_few_free_le_of_apply_eq (hb : b ≤ m)
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (F : (Fin m → Bool) ≃ Fin (2 ^ m))
    (T ExT : Finset (Fin (2 ^ m))) (QT : Finset (Fin b → Bool)) (w : Fin m → Bool)
    (hw : cellOf hb w ∈ QT) (r z₁ : ℕ) (A : Finset (Fin (2 ^ m))) (hAT : A ⊆ T)
    (N μ κ κ₁ β η₂ φ t : ℝ) (hN : 0 < N) (hμ : 0 < μ) (hκ₁ : 0 ≤ κ₁) (hη₂ : 0 ≤ η₂)
    (hη₂' : η₂ ≤ 1 / 4) (hη₂r : 2 * ((r : ℝ) + 1) * η₂ ≤ 1) (ht : μ * (m + 1 : ℕ) ≤ t)
    (hz₁ : (z₁ : ℝ) ≤ μ * (2 ^ (m - b) - m))
    (hκ : κ * 2 ^ (m - b) ≤ κ₁ * (2 ^ (m - b) - m))
    (hEx : ∀ u, cellOf hb u ∈ nearCells QT → F u ∉ ExT)
    (hP1 : ∀ y q, (colSet H y ∩ (cellSet hb q).image F).card < z₁)
    (hC4 : ∀ q ∈ nearCells QT, ∀ C ⊆ T, φ * T.card ≤ C.card →
      ((((cellSet hb q).image F).filter
        (fun x => η₂ * C.card < ((rowSet H x ∩ C).card : ℝ))).card : ℝ) < κ * 2 ^ (m - b))
    (hβA : ∀ x ∉ ExT, ((rowSet H x ∩ A).card : ℝ) ≤ β)
    (hφ : φ * T.card ≤ N / 2 * Real.exp (-1.39 * t))
    (hA : N / 2 + (r + 1) * β ≤ A.card) (j₀ : Fin (m + 1)) (x₀ : Fin (2 ^ m)) :
    (((labellings hb F).filter (fun σ => σ (nbhdTuple w j₀) = x₀ ∧
        ((freeAt H σ w A).card : ℝ) < N / 2 * Real.exp (-1.39 * t))).card : ℝ) ≤
      killBound (m + 1) r μ κ₁ t *
        ((labellings hb F).filter (fun σ => σ (nbhdTuple w j₀) = x₀)).card := by
  obtain ⟨h2, h3⟩ :=
    pool_conditions hb H F T ExT QT w hw A hAT N κ κ₁ β η₂ φ t hκ hEx hC4 hβA hφ
  unfold labellings freeAt killBound
  exact card_coloredBij_few_free_le_of_apply_eq (Nat.succ_le_succ (Nat.zero_le m)) (cellOf hb)
    (poolOf hb F) (nbhdTuple w) (nbhdTuple_injective w) ⟨F, self_mem_labellings hb F⟩ r
    (rowSet H) A N μ κ₁ β η₂ t (2 ^ (m - b) - m) hN hμ hκ₁ hη₂ hη₂' hη₂r ht
    (card_pool_nbhdTuple hb F w) j₀ x₀ hA
    (fun j y _ => card_pool_filter_mem_rowSet_le hb H F z₁ μ hz₁ hP1 _ y) h2 h3

/-- **Claim 5, (E4).** Every vertex `y` is free at every place `w` for at least the proportion
`(1 - μ) ^ (m + 1)` of the labellings. -/
theorem card_labellings_forall_notMem_ge (hb : b ≤ m) (H : Finset (Fin (2 ^ m) × Fin (2 ^ m)))
    (F : (Fin m → Bool) ≃ Fin (2 ^ m)) (w : Fin m → Bool) (y : Fin (2 ^ m)) (z₁ : ℕ) (μ : ℝ)
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (hz₁ : (z₁ : ℝ) ≤ μ * (2 ^ (m - b) - m))
    (hP1 : ∀ y q, (colSet H y ∩ (cellSet hb q).image F).card < z₁) :
    (1 - μ) ^ (m + 1) * (labellings hb F).card ≤
      (((labellings hb F).filter
        (fun σ => ∀ j, y ∉ rowSet H (σ (nbhdTuple w j)))).card : ℝ) := by
  unfold labellings
  exact card_coloredBij_forall_notMem_ge (cellOf hb) (poolOf hb F) (nbhdTuple w)
    (nbhdTuple_injective w) ⟨F, self_mem_labellings hb F⟩ (rowSet H) y μ (2 ^ (m - b) - m) hμ
    hμ1 (card_pool_nbhdTuple hb F w)
    (fun j => card_pool_filter_mem_rowSet_le hb H F z₁ μ hz₁ hP1 _ y)

end PlacesOfCube

end Erdos1035Attempt

#print axioms Erdos1035Attempt.card_coloredBij_few_free_le
#print axioms Erdos1035Attempt.card_coloredBij_few_free_le_of_apply_eq
#print axioms Erdos1035Attempt.card_coloredBij_forall_notMem_ge
#print axioms Erdos1035Attempt.card_labellings_few_free_le
#print axioms Erdos1035Attempt.card_labellings_few_free_le_of_apply_eq
#print axioms Erdos1035Attempt.card_labellings_forall_notMem_ge
