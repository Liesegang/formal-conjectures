import FormalConjectures.ErdosProblems.«1035»

/-!
# A decomposition with marks (Lemma M of `DECOMPOSITION.md`)

**This file does not prove Erdős 1035.** It proves one ingredient of the human-style proof of
Theorem R (`POLYNOMIAL_BOUND.md`). Theorem R as a whole is not formalized.

## Setting

`H` is a set of pairs in `X × Y`. For `x : X` the set `rowSet H x` holds the `y` with
`(x, y) ∈ H`, and for `y : Y` the set `colSet H y` holds the `x` with `(x, y) ∈ H`.

A partition of `Y` is given by a function `part : Y → Finset Y` (`part y` is the part of `y`).
Every part has a set of exceptional vertices of `X`; `Ex y` is the set that belongs to the part
of `y`.

## Main result

`exists_marked_partition` is Lemma M. The proof differs from the one in `DECOMPOSITION.md`: it
is an induction on the size of the part that is split, and it does not use the energy of the
partition. The total size of the split-off parts is bounded through the depth of the vertices,
as a referee of the document suggested, so statement (d) has the factor `1 + 2δ/(η₂κ)`, which is
smaller than the factor `1 + 64δ/(κη₂³)` of the document.
-/

namespace Erdos1035Attempt

open Finset

section Decomposition

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- The neighbours of `x` in `Y`. -/
def rowSet (H : Finset (X × Y)) (x : X) : Finset Y :=
  univ.filter (fun y => (x, y) ∈ H)

/-- The neighbours of `y` in `X`. -/
def colSet (H : Finset (X × Y)) (y : Y) : Finset X :=
  univ.filter (fun x => (x, y) ∈ H)

/-- Counting the pairs of `H` between `A` and `B` from both sides. -/
theorem sum_card_rowSet_inter (H : Finset (X × Y)) (A : Finset X) (B : Finset Y) :
    ∑ x ∈ A, (rowSet H x ∩ B).card = ∑ y ∈ B, (colSet H y ∩ A).card := by
  have h1 : ∀ x, (rowSet H x ∩ B).card = ∑ y ∈ B, if (x, y) ∈ H then 1 else 0 := fun x => by
    rw [← Finset.card_filter]
    congr 1
    ext y
    simp [rowSet, and_comm]
  have h2 : ∀ y, (colSet H y ∩ A).card = ∑ x ∈ A, if (x, y) ∈ H then 1 else 0 := fun y => by
    rw [← Finset.card_filter]
    congr 1
    ext x
    simp [colSet, and_comm]
  simp only [h1, h2]
  exact Finset.sum_comm

/-- A bipartite graph with at least `e > 0` edges between `A` and `B` has a non-empty subgraph in
which every vertex on the side of `A` has degree at least `e / (2 |A|)` and every vertex on the
side of `B` has degree at least `e / (2 |B|)`. -/
theorem exists_dense_subgraph (H : Finset (X × Y)) (A : Finset X) (B : Finset Y) (e : ℝ)
    (he : 0 < e) (hle : e ≤ ∑ x ∈ A, ((rowSet H x ∩ B).card : ℝ)) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, A'.Nonempty ∧ B'.Nonempty ∧
      (∀ x ∈ A', e / (2 * A.card) ≤ ((rowSet H x ∩ B').card : ℝ)) ∧
      (∀ y ∈ B', e / (2 * B.card) ≤ ((colSet H y ∩ A').card : ℝ)) := by
  classical
  have hA : A.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hle
    linarith
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hcA : 0 < e / (2 * A.card) := by positivity
  have hcB : 0 ≤ e / (2 * B.card) := by positivity
  -- the potential
  have hfAB : 0 ≤ ∑ x ∈ A, ((rowSet H x ∩ B).card : ℝ) - e / (2 * A.card) * A.card -
      e / (2 * B.card) * B.card := by
    have h1 : e / (2 * A.card) * A.card = e / 2 := by
      have := hApos.ne'
      field_simp
    have h2 : e / (2 * B.card) * B.card ≤ e / 2 := by
      by_cases hB0 : (B.card : ℝ) = 0
      · rw [hB0]
        simp only [mul_zero]
        linarith
      · have h3 : e / (2 * B.card) * B.card = e / 2 := by field_simp
        exact h3.le
    linarith
  obtain ⟨⟨A₁, B₁⟩, hmem₁, hmax₁⟩ := Finset.exists_max_image (A.powerset ×ˢ B.powerset)
    (fun p : Finset X × Finset Y => ∑ x ∈ p.1, ((rowSet H x ∩ p.2).card : ℝ) -
      e / (2 * A.card) * p.1.card - e / (2 * B.card) * p.2.card)
    ⟨(A, B), by simp⟩
  -- a maximizer whose first component is not empty
  have key : ∃ p ∈ A.powerset ×ˢ B.powerset,
      (∀ p' ∈ A.powerset ×ˢ B.powerset,
        ∑ x ∈ p'.1, ((rowSet H x ∩ p'.2).card : ℝ) - e / (2 * A.card) * p'.1.card -
          e / (2 * B.card) * p'.2.card ≤
        ∑ x ∈ p.1, ((rowSet H x ∩ p.2).card : ℝ) - e / (2 * A.card) * p.1.card -
          e / (2 * B.card) * p.2.card) ∧ p.1.Nonempty := by
    by_cases hne : A₁.Nonempty
    · exact ⟨(A₁, B₁), hmem₁, hmax₁, hne⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hf0 : ∑ x ∈ A₁, ((rowSet H x ∩ B₁).card : ℝ) - e / (2 * A.card) * A₁.card -
          e / (2 * B.card) * B₁.card ≤ 0 := by
        rw [hne]
        simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero,
          zero_sub]
        have : 0 ≤ e / (2 * B.card) * B₁.card := mul_nonneg hcB (Nat.cast_nonneg _)
        linarith
      refine ⟨(A, B), by simp, fun p' hp' => ?_, hA⟩
      exact (hmax₁ p' hp').trans (hf0.trans hfAB)
  obtain ⟨⟨A', B'⟩, hmem, hmax, hne⟩ := key
  rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hmem
  -- degrees on the side of `A`
  have hdegA : ∀ x ∈ A', e / (2 * A.card) ≤ ((rowSet H x ∩ B').card : ℝ) := by
    intro x hx
    have h1 := hmax (A'.erase x, B') (by
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
      exact ⟨(Finset.erase_subset _ _).trans hmem.1, hmem.2⟩)
    have h2 := Finset.add_sum_erase A' (fun x => ((rowSet H x ∩ B').card : ℝ)) hx
    have h3 : ((A'.erase x).card : ℝ) = A'.card - 1 := Finset.cast_card_erase_of_mem hx
    simp only at h1 h2
    rw [h3] at h1
    nlinarith
  -- degrees on the side of `B`
  have hdegB : ∀ y ∈ B', e / (2 * B.card) ≤ ((colSet H y ∩ A').card : ℝ) := by
    intro y hy
    have h1 := hmax (A', B'.erase y) (by
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
      exact ⟨hmem.1, (Finset.erase_subset _ _).trans hmem.2⟩)
    have h4 : ∑ x ∈ A', ((rowSet H x ∩ B').card : ℝ) =
        ∑ y' ∈ B', ((colSet H y' ∩ A').card : ℝ) := by
      exact_mod_cast sum_card_rowSet_inter H A' B'
    have h5 : ∑ x ∈ A', ((rowSet H x ∩ B'.erase y).card : ℝ) =
        ∑ y' ∈ B'.erase y, ((colSet H y' ∩ A').card : ℝ) := by
      exact_mod_cast sum_card_rowSet_inter H A' (B'.erase y)
    have h2 := Finset.add_sum_erase B' (fun y' => ((colSet H y' ∩ A').card : ℝ)) hy
    have h3 : ((B'.erase y).card : ℝ) = B'.card - 1 := Finset.cast_card_erase_of_mem hy
    simp only at h1 h2
    rw [h3, h5] at h1
    rw [h4] at h1
    nlinarith
  refine ⟨A', hmem.1, B', hmem.2, hne, ?_, hdegA, hdegB⟩
  obtain ⟨x, hx⟩ := hne
  have h1 := hdegA x hx
  have h2 : (0 : ℝ) < ((rowSet H x ∩ B').card : ℝ) := lt_of_lt_of_le hcA h1
  have h3 : 0 < (rowSet H x ∩ B').card := by exact_mod_cast h2
  obtain ⟨y, hy⟩ := Finset.card_pos.1 h3
  exact ⟨y, (Finset.mem_inter.1 hy).2⟩

/-- For a partition given by `part`, the proportions of a set `S` in the parts of all vertices
add up to `|S|`. -/
theorem sum_card_inter_part_div (part : Y → Finset Y) (h1 : ∀ y, y ∈ part y)
    (h2 : ∀ y, ∀ y' ∈ part y, part y' = part y) (S : Finset Y) :
    ∑ y, ((S ∩ part y).card : ℝ) / (part y).card = S.card := by
  have hsymm : ∀ y y', y' ∈ part y ↔ y ∈ part y' := fun y y' =>
    ⟨fun h => by rw [h2 y y' h]; exact h1 y, fun h => by rw [h2 y' y h]; exact h1 y'⟩
  have hterm : ∀ y, ((S ∩ part y).card : ℝ) / (part y).card =
      ∑ y' ∈ S, if y' ∈ part y then (1 : ℝ) / (part y).card else 0 := by
    intro y
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter]
    ring
  simp only [hterm]
  rw [Finset.sum_comm]
  have hinner : ∀ y' ∈ S,
      ∑ y, (if y' ∈ part y then (1 : ℝ) / (part y).card else 0) = 1 := by
    intro y' _
    have hrw : ∀ y, (if y' ∈ part y then (1 : ℝ) / (part y).card else 0) =
        if y ∈ part y' then (1 : ℝ) / (part y').card else 0 := by
      intro y
      by_cases h : y ∈ part y'
      · rw [if_pos h, if_pos ((hsymm y y').2 h), h2 y' y h]
      · rw [if_neg h, if_neg (fun h' => h ((hsymm y y').1 h'))]
    simp only [hrw]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    have hpos : (0 : ℝ) < (part y').card := by
      exact_mod_cast Finset.card_pos.2 ⟨y', h1 y'⟩
    have := hpos.ne'
    field_simp
  rw [Finset.sum_congr rfl hinner]
  simp

/-- The properties of a marked partition of the set `T`. The marks `Mk` and the depth `j` are
inherited from the parts that contain `T`, and `a` is the size of the split-off part of which
`T` is a remainder. -/
def IsMarkedPartition (H : Finset (X × Y)) (η₂ κ φ : ℝ) (T : Finset Y) (Mk : Finset X) (j : ℕ)
    (a : ℝ) (part : Y → Finset Y) (mk : Y → Finset X) (dep : Y → ℕ) : Prop :=
  (∀ y ∈ T, y ∈ part y ∧ part y ⊆ T) ∧
  (∀ y ∈ T, ∀ y' ∈ part y, part y' = part y ∧ mk y' = mk y ∧ dep y' = dep y) ∧
  (∀ y ∈ T, Mk ⊆ mk y ∧ j ≤ dep y ∧
    (dep y : ℝ) * (η₂ * κ * Fintype.card X / 2) ≤ ((colSet H y ∩ mk y).card : ℝ) ∧
    (mk y).card ≤ dep y * ⌈κ * Fintype.card X⌉₊) ∧
  (∀ y ∈ T, ∀ C ⊆ part y, φ * (part y).card ≤ C.card →
    ((univ.filter (fun x => x ∉ mk y ∧
      ((rowSet H x ∩ part y).card : ℝ) < η₂ / 8 * (part y).card ∧
      η₂ * C.card < ((rowSet H x ∩ C).card : ℝ))).card : ℝ) < κ * Fintype.card X) ∧
  (∀ x, x ∉ Mk → ((T.filter (fun y => x ∈ mk y)).card : ℝ) ≤
    2 / η₂ * ((rowSet H x ∩ T.filter (fun y => x ∈ mk y)).card : ℝ)) ∧
  (∀ d : ℝ, 0 < d → d ≤ 1 →
    ((T.filter (fun y => ((part y).card : ℝ) ≤
      d * (η₂ * φ / 2 * d) ^ (dep y - j) * a)).card : ℝ) ≤
      min (T.card : ℝ) (d * a) + d * ∑ y ∈ T, ((dep y : ℝ) - j))

/-- The recursive form of Lemma M: every set `T` with inherited marks has a marked partition. -/
theorem exists_marked_partition_aux (H : Finset (X × Y)) (η₂ κ φ : ℝ)
    (hη₂ : 0 < η₂) (hκM : 1 ≤ κ * Fintype.card X) (hφ : 0 < φ) (k : ℕ) :
    ∀ T : Finset Y, T.card = k → ∀ (Mk : Finset X) (j : ℕ) (a : ℝ),
      (∀ y ∈ T, (j : ℝ) * (η₂ * κ * Fintype.card X / 2) ≤ ((colSet H y ∩ Mk).card : ℝ)) →
      Mk.card ≤ j * ⌈κ * Fintype.card X⌉₊ → 0 ≤ a →
      ∃ (part : Y → Finset Y) (mk : Y → Finset X) (dep : Y → ℕ),
        IsMarkedPartition H η₂ κ φ T Mk j a part mk dep := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro T hT Mk j a hN1 hN2 ha
  by_cases hleaf : ∀ C ⊆ T, φ * T.card ≤ C.card →
      ((univ.filter (fun x => x ∉ Mk ∧
        ((rowSet H x ∩ T).card : ℝ) < η₂ / 8 * T.card ∧
        η₂ * C.card < ((rowSet H x ∩ C).card : ℝ))).card : ℝ) < κ * Fintype.card X
  · -- a leaf: `T` is one part
    refine ⟨fun _ => T, fun _ => Mk, fun _ => j, ?_⟩
    unfold IsMarkedPartition
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun y hy => ⟨hy, Finset.Subset.refl _⟩
    · exact fun y _ y' _ => ⟨rfl, rfl, rfl⟩
    · exact fun y hy => ⟨Finset.Subset.refl _, le_rfl, hN1 y hy, hN2⟩
    · exact fun y _ C hC hφC => hleaf C hC hφC
    · intro x hx
      rw [Finset.filter_false_of_mem (fun _ _ => hx)]
      simp
    · intro d hd0 _
      simp only [Nat.sub_self, pow_zero, mul_one, sub_self, Finset.sum_const_zero, mul_zero,
        add_zero]
      by_cases h : (T.card : ℝ) ≤ d * a
      · rw [Finset.filter_true_of_mem (fun _ _ => h), min_eq_left h]
      · rw [Finset.filter_false_of_mem (fun _ _ => h)]
        simp only [Finset.card_empty, Nat.cast_zero]
        exact le_min (Nat.cast_nonneg _) (mul_nonneg hd0.le ha)
  · -- an internal node: split off a part
    push Not at hleaf
    obtain ⟨C, hCT, hφC, hK⟩ := hleaf
    have hM1 : (0 : ℝ) < κ * Fintype.card X := lt_of_lt_of_le one_pos hκM
    obtain ⟨K₀, hK₀𝒦, hK₀card⟩ := Finset.exists_subset_card_eq (Nat.ceil_le.2 hK)
    have hK₀pos : 0 < K₀.card := by
      rw [hK₀card]
      exact Nat.ceil_pos.2 hM1
    have hK₀pos' : (0 : ℝ) < K₀.card := by exact_mod_cast hK₀pos
    have hK₀ge : κ * Fintype.card X ≤ (K₀.card : ℝ) := by
      rw [hK₀card]
      exact Nat.le_ceil _
    have hK₀mem : ∀ x ∈ K₀, x ∉ Mk ∧ ((rowSet H x ∩ T).card : ℝ) < η₂ / 8 * T.card ∧
        η₂ * C.card < ((rowSet H x ∩ C).card : ℝ) :=
      fun x hx => (Finset.mem_filter.1 (hK₀𝒦 hx)).2
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 hK₀pos
    -- sizes
    have hTpos : (0 : ℝ) < T.card := by
      by_contra h
      have h0 : (T.card : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
      have := (hK₀mem x₀ hx₀).2.1
      rw [h0, mul_zero] at this
      exact absurd this (not_lt.2 (Nat.cast_nonneg _))
    have hCpos : (0 : ℝ) < C.card := lt_of_lt_of_le (mul_pos hφ hTpos) hφC
    have hC2 : 2 * (C.card : ℝ) ≤ T.card := by
      by_contra h
      rw [not_le] at h
      have h1 : ((rowSet H x₀ ∩ C).card : ℝ) ≤ (rowSet H x₀ ∩ T).card := by
        exact_mod_cast Finset.card_le_card
          (Finset.inter_subset_inter (Finset.Subset.refl _) hCT)
      nlinarith [(hK₀mem x₀ hx₀).2.1, (hK₀mem x₀ hx₀).2.2, mul_lt_mul_of_pos_left h hη₂,
        mul_pos hη₂ hCpos]
    -- the dense subgraph
    have hedges : η₂ * C.card * K₀.card ≤ ∑ x ∈ K₀, ((rowSet H x ∩ C).card : ℝ) := by
      calc η₂ * C.card * K₀.card = ∑ _x ∈ K₀, η₂ * (C.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
        _ ≤ ∑ x ∈ K₀, ((rowSet H x ∩ C).card : ℝ) :=
            Finset.sum_le_sum fun x hx => (hK₀mem x hx).2.2.le
    obtain ⟨K', hK'K₀, C', hC'C, hK'ne, hC'ne, hdegK, hdegC⟩ :=
      exists_dense_subgraph H K₀ C (η₂ * C.card * K₀.card)
        (mul_pos (mul_pos hη₂ hCpos) hK₀pos') hedges
    have hK₀ne := hK₀pos'.ne'
    have hCne := hCpos.ne'
    have hdegK' : ∀ x ∈ K', η₂ * C.card / 2 ≤ ((rowSet H x ∩ C').card : ℝ) := by
      intro x hx
      have := hdegK x hx
      have h1 : η₂ * C.card * K₀.card / (2 * K₀.card) = η₂ * C.card / 2 := by field_simp
      rwa [h1] at this
    have hdegC' : ∀ y ∈ C', η₂ * κ * Fintype.card X / 2 ≤ ((colSet H y ∩ K').card : ℝ) := by
      intro y hy
      have := hdegC y hy
      have h1 : η₂ * C.card * K₀.card / (2 * C.card) = η₂ * K₀.card / 2 := by field_simp
      rw [h1] at this
      have h2 := mul_le_mul_of_nonneg_left hK₀ge hη₂.le
      linarith
    have hK'mem : ∀ x ∈ K', x ∉ Mk := fun x hx => (hK₀mem x (hK'K₀ hx)).1
    have hC'T : C' ⊆ T := hC'C.trans hCT
    have hC'card : (C'.card : ℝ) ≤ C.card := by exact_mod_cast Finset.card_le_card hC'C
    obtain ⟨x₁, hx₁⟩ := hK'ne
    have hC'big : η₂ * φ / 2 * T.card ≤ (C'.card : ℝ) := by
      have h1 := hdegK' x₁ hx₁
      have h2 : ((rowSet H x₁ ∩ C').card : ℝ) ≤ C'.card := by
        exact_mod_cast Finset.card_le_card Finset.inter_subset_right
      have h3 := mul_le_mul_of_nonneg_left hφC hη₂.le
      linarith
    have hC'pos : 0 < C'.card := hC'ne.card_pos
    have hC'lt : C'.card < T.card := by
      have h2 : (0 : ℝ) < C'.card := by exact_mod_cast hC'pos
      have h3 : (C'.card : ℝ) < T.card := by linarith
      exact_mod_cast h3
    have hRT : T \ C' ⊆ T := Finset.sdiff_subset
    have hRlt : (T \ C').card < T.card := by
      rw [Finset.card_sdiff_of_subset hC'T]
      omega
    have hmemR : ∀ y ∈ T, y ∉ C' → y ∈ T \ C' :=
      fun y hy hyC => Finset.mem_sdiff.2 ⟨hy, hyC⟩
    -- the two smaller problems
    have hN1₁ : ∀ y ∈ C', ((j + 1 : ℕ) : ℝ) * (η₂ * κ * Fintype.card X / 2) ≤
        ((colSet H y ∩ (Mk ∪ K')).card : ℝ) := by
      intro y hy
      have h1 := hN1 y (hC'T hy)
      have h2 := hdegC' y hy
      have h4 : Disjoint (colSet H y ∩ Mk) (colSet H y ∩ K') := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        exact hK'mem x (Finset.mem_inter.1 hx').2 (Finset.mem_inter.1 hx).2
      rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint h4]
      push_cast
      linarith
    have hN2₁ : (Mk ∪ K').card ≤ (j + 1) * ⌈κ * Fintype.card X⌉₊ := by
      have h2 : K'.card ≤ ⌈κ * Fintype.card X⌉₊ := hK₀card ▸ Finset.card_le_card hK'K₀
      calc (Mk ∪ K').card ≤ Mk.card + K'.card := Finset.card_union_le Mk K'
        _ ≤ j * ⌈κ * Fintype.card X⌉₊ + ⌈κ * Fintype.card X⌉₊ := Nat.add_le_add hN2 h2
        _ = (j + 1) * ⌈κ * Fintype.card X⌉₊ := by ring
    obtain ⟨p₁, m₁, d₁, h₁⟩ := ih C'.card (hT ▸ hC'lt) C' rfl (Mk ∪ K') (j + 1)
      (C'.card : ℝ) hN1₁ hN2₁ (Nat.cast_nonneg _)
    obtain ⟨p₂, m₂, d₂, h₂⟩ := ih (T \ C').card (hT ▸ hRlt) (T \ C') rfl Mk j a
      (fun y hy => hN1 y (hRT hy)) hN2 ha
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h₁
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h₂
    refine ⟨fun y => if y ∈ C' then p₁ y else p₂ y, fun y => if y ∈ C' then m₁ y else m₂ y,
      fun y => if y ∈ C' then d₁ y else d₂ y, ?_⟩
    unfold IsMarkedPartition
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y hy
      by_cases hyC : y ∈ C'
      · simp only [if_pos hyC]
        exact ⟨(a1 y hyC).1, (a1 y hyC).2.trans hC'T⟩
      · simp only [if_neg hyC]
        exact ⟨(b1 y (hmemR y hy hyC)).1, (b1 y (hmemR y hy hyC)).2.trans hRT⟩
    · intro y hy y' hy'
      by_cases hyC : y ∈ C'
      · simp only [if_pos hyC] at hy' ⊢
        have hy'C : y' ∈ C' := (a1 y hyC).2 hy'
        simp only [if_pos hy'C]
        exact a2 y hyC y' hy'
      · simp only [if_neg hyC] at hy' ⊢
        have hy'R : y' ∈ T \ C' := (b1 y (hmemR y hy hyC)).2 hy'
        have hy'C : y' ∉ C' := (Finset.mem_sdiff.1 hy'R).2
        simp only [if_neg hy'C]
        exact b2 y (hmemR y hy hyC) y' hy'
    · intro y hy
      by_cases hyC : y ∈ C'
      · simp only [if_pos hyC]
        obtain ⟨c1, c2, c3, c4⟩ := a3 y hyC
        exact ⟨Finset.subset_union_left.trans c1, (Nat.le_succ j).trans c2, c3, c4⟩
      · simp only [if_neg hyC]
        exact b3 y (hmemR y hy hyC)
    · intro y hy
      by_cases hyC : y ∈ C'
      · simp only [if_pos hyC]
        exact a4 y hyC
      · simp only [if_neg hyC]
        exact b4 y (hmemR y hy hyC)
    · intro x hx
      have hsplit : T.filter (fun y => x ∈ (if y ∈ C' then m₁ y else m₂ y)) =
          C'.filter (fun y => x ∈ m₁ y) ∪ (T \ C').filter (fun y => x ∈ m₂ y) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
        by_cases hyC : y ∈ C'
        · simp [hyC, hC'T hyC]
        · simp [hyC]
      have hdisj : Disjoint (C'.filter (fun y => x ∈ m₁ y))
          ((T \ C').filter (fun y => x ∈ m₂ y)) := by
        rw [Finset.disjoint_left]
        intro y hy hy'
        exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 hy').1).2 (Finset.mem_filter.1 hy).1
      have h1 : ((C'.filter (fun y => x ∈ m₁ y)).card : ℝ) ≤
          2 / η₂ * ((rowSet H x ∩ C'.filter (fun y => x ∈ m₁ y)).card : ℝ) := by
        by_cases hxK : x ∈ K'
        · have hall : C'.filter (fun y => x ∈ m₁ y) = C' :=
            Finset.filter_true_of_mem fun y hy => (a3 y hy).1 (Finset.mem_union_right _ hxK)
          rw [hall]
          have h3 := hdegK' x hxK
          have h4 := mul_le_mul_of_nonneg_right hC'card hη₂.le
          rw [div_mul_eq_mul_div, le_div_iff₀ hη₂]
          linarith
        · exact a5 x (fun h => (Finset.mem_union.1 h).elim hx hxK)
      have h2 := b5 x hx
      rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.inter_union_distrib_left,
        Finset.card_union_of_disjoint
          (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right)]
      push_cast
      linarith
    · intro d hd0 hd1
      have hq : 0 ≤ η₂ * φ / 2 * d := by positivity
      have hTeq : C' ∪ T \ C' = T := Finset.union_sdiff_of_subset hC'T
      have hdisjT : Disjoint C' (T \ C') := Finset.disjoint_sdiff
      have hsumsplit : ∑ y ∈ T, (((if y ∈ C' then d₁ y else d₂ y : ℕ) : ℝ) - j) =
          ∑ y ∈ C', ((d₁ y : ℝ) - j) + ∑ y ∈ T \ C', ((d₂ y : ℝ) - j) := by
        conv_lhs => rw [← hTeq]
        rw [Finset.sum_union hdisjT]
        congr 1
        · exact Finset.sum_congr rfl fun y hy => by rw [if_pos hy]
        · exact Finset.sum_congr rfl fun y hy => by rw [if_neg (Finset.mem_sdiff.1 hy).2]
      have hs1 : ∑ y ∈ C', ((d₁ y : ℝ) - j) =
          ∑ y ∈ C', ((d₁ y : ℝ) - ((j + 1 : ℕ) : ℝ)) + C'.card := by
        have h : ∀ y ∈ C', ((d₁ y : ℝ) - j) = ((d₁ y : ℝ) - ((j + 1 : ℕ) : ℝ)) + 1 :=
          fun y _ => by
            push_cast
            ring
        rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_one]
      have hs2 : 0 ≤ ∑ y ∈ T \ C', ((d₂ y : ℝ) - j) :=
        Finset.sum_nonneg fun y hy => sub_nonneg.2 (by exact_mod_cast (b3 y hy).2.1)
      have hs3 : 0 ≤ ∑ y ∈ C', ((d₁ y : ℝ) - ((j + 1 : ℕ) : ℝ)) :=
        Finset.sum_nonneg fun y hy => sub_nonneg.2 (by exact_mod_cast (a3 y hy).2.1)
      rw [hsumsplit, hs1]
      by_cases hsmall : (T.card : ℝ) ≤ d * a
      · rw [min_eq_left hsmall]
        refine le_trans (Nat.cast_le.2 (Finset.card_filter_le _ _)) ?_
        have h2 : 0 ≤ d * (∑ y ∈ C', ((d₁ y : ℝ) - ((j + 1 : ℕ) : ℝ)) + C'.card +
            ∑ y ∈ T \ C', ((d₂ y : ℝ) - j)) :=
          mul_nonneg hd0.le (by
            have : (0 : ℝ) ≤ C'.card := Nat.cast_nonneg _
            linarith)
        linarith
      · rw [not_le] at hsmall
        have hfsplit : T.filter (fun y => (((if y ∈ C' then p₁ y else p₂ y).card : ℝ)) ≤
            d * (η₂ * φ / 2 * d) ^ ((if y ∈ C' then d₁ y else d₂ y) - j) * a) =
            C'.filter (fun y => ((p₁ y).card : ℝ) ≤ d * (η₂ * φ / 2 * d) ^ (d₁ y - j) * a) ∪
            (T \ C').filter
              (fun y => ((p₂ y).card : ℝ) ≤ d * (η₂ * φ / 2 * d) ^ (d₂ y - j) * a) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
          by_cases hyC : y ∈ C'
          · simp [hyC, hC'T hyC]
          · simp [hyC]
        have hC1 : ((C'.filter (fun y => ((p₁ y).card : ℝ) ≤
            d * (η₂ * φ / 2 * d) ^ (d₁ y - j) * a)).card : ℝ) ≤
            d * C'.card + d * ∑ y ∈ C', ((d₁ y : ℝ) - ((j + 1 : ℕ) : ℝ)) := by
          have hsub : C'.filter (fun y => ((p₁ y).card : ℝ) ≤
              d * (η₂ * φ / 2 * d) ^ (d₁ y - j) * a) ⊆
              C'.filter (fun y => ((p₁ y).card : ℝ) ≤
                d * (η₂ * φ / 2 * d) ^ (d₁ y - (j + 1)) * C'.card) := by
            intro y hy
            rw [Finset.mem_filter] at hy ⊢
            refine ⟨hy.1, hy.2.trans ?_⟩
            have hdy : d₁ y - j = (d₁ y - (j + 1)) + 1 := by
              have := (a3 y hy.1).2.1
              omega
            rw [hdy, pow_succ]
            have h1 : η₂ * φ / 2 * d * a ≤ C'.card := by
              have : η₂ * φ / 2 * (d * a) ≤ η₂ * φ / 2 * T.card :=
                mul_le_mul_of_nonneg_left hsmall.le (by positivity)
              linarith
            have h2 : 0 ≤ d * (η₂ * φ / 2 * d) ^ (d₁ y - (j + 1)) := by positivity
            calc d * ((η₂ * φ / 2 * d) ^ (d₁ y - (j + 1)) * (η₂ * φ / 2 * d)) * a
                = d * (η₂ * φ / 2 * d) ^ (d₁ y - (j + 1)) * (η₂ * φ / 2 * d * a) := by ring
              _ ≤ d * (η₂ * φ / 2 * d) ^ (d₁ y - (j + 1)) * C'.card :=
                  mul_le_mul_of_nonneg_left h1 h2
          have h3 := a6 d hd0 hd1
          have h4 : min (C'.card : ℝ) (d * C'.card) ≤ d * C'.card := min_le_right _ _
          have h5 : ((C'.filter (fun y => ((p₁ y).card : ℝ) ≤
              d * (η₂ * φ / 2 * d) ^ (d₁ y - j) * a)).card : ℝ) ≤
              ((C'.filter (fun y => ((p₁ y).card : ℝ) ≤
                d * (η₂ * φ / 2 * d) ^ (d₁ y - (j + 1)) * C'.card)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
          linarith
        have hR1 := b6 d hd0 hd1
        have hR2 : min ((T \ C').card : ℝ) (d * a) ≤ min (T.card : ℝ) (d * a) :=
          min_le_min (by exact_mod_cast Finset.card_le_card hRT) le_rfl
        rw [hfsplit]
        have h5 := (Nat.cast_le (α := ℝ)).2 (Finset.card_union_le
          (C'.filter (fun y => ((p₁ y).card : ℝ) ≤ d * (η₂ * φ / 2 * d) ^ (d₁ y - j) * a))
          ((T \ C').filter
            (fun y => ((p₂ y).card : ℝ) ≤ d * (η₂ * φ / 2 * d) ^ (d₂ y - j) * a)))
        push_cast at h5
        have h6 : d * (∑ y ∈ C', ((d₁ y : ℝ) - ((j + 1 : ℕ) : ℝ)) + C'.card +
            ∑ y ∈ T \ C', ((d₂ y : ℝ) - j)) =
            d * C'.card + d * ∑ y ∈ C', ((d₁ y : ℝ) - ((j + 1 : ℕ) : ℝ)) +
              d * ∑ y ∈ T \ C', ((d₂ y : ℝ) - j) := by
          ring
        linarith

/-- **Lemma M.** Let every `y : Y` have at most `δ |X|` neighbours in `X`. Then there are a
partition of `Y` (the part of `y` is `part y`) and sets `Ex y ⊆ X`, one for every part, such that

* (a) for every part `T` and every `C ⊆ T` with `|C| ≥ φ |T|`, fewer than `κ |X|` vertices
  outside `Ex` have more than `η₂ |C|` neighbours in `C`;
* (b) every vertex outside `Ex` has fewer than `(η₂ / 8) |T|` neighbours in `T`, and
  `|Ex| ≤ (10 δ / η₂) |X| + ν`, where `ν = 2 δ / (η₂ κ)`;
* (c) for every `x`, the parts whose set `Ex` contains `x` have at most `(10 / η₂) |P(x)|`
  vertices in total;
* (d) for every `D ≥ 0`, at most `(1 + ν) 2 ^ (-D) |Y|` vertices lie in parts with at most
  `|Y| 2 ^ (-ν L - (ν + 1) D)` vertices, where `L = log₂ (2 / (η₂ φ))`. -/
theorem exists_marked_partition (H : Finset (X × Y)) (δ η₂ κ φ : ℝ)
    (hη₂ : 0 < η₂) (hη₂' : η₂ ≤ 1 / 4) (hκ : 0 < κ)
    (hκM : 1 ≤ κ * Fintype.card X) (hφ : 0 < φ) (hφ' : φ ≤ 1 / 2)
    (hdeg : ∀ y, ((colSet H y).card : ℝ) ≤ δ * Fintype.card X) :
    ∃ (part : Y → Finset Y) (Ex : Y → Finset X),
      (∀ y, y ∈ part y) ∧
      (∀ y, ∀ y' ∈ part y, part y' = part y ∧ Ex y' = Ex y) ∧
      (∀ y, ∀ C ⊆ part y, φ * (part y).card ≤ C.card →
        ((univ.filter (fun x => x ∉ Ex y ∧
          η₂ * C.card < ((rowSet H x ∩ C).card : ℝ))).card : ℝ) < κ * Fintype.card X) ∧
      (∀ y, ∀ x, x ∉ Ex y → ((rowSet H x ∩ part y).card : ℝ) < η₂ / 8 * (part y).card) ∧
      (∀ y, ((Ex y).card : ℝ) ≤ 10 * δ / η₂ * Fintype.card X + 2 * δ / (η₂ * κ)) ∧
      (∀ x, ((univ.filter (fun y => x ∈ Ex y)).card : ℝ) ≤ 10 / η₂ * (rowSet H x).card) ∧
      (∀ D : ℝ, 0 ≤ D →
        ((univ.filter (fun y => ((part y).card : ℝ) ≤ Fintype.card Y *
            (2 : ℝ) ^ (-(2 * δ / (η₂ * κ)) * Real.logb 2 (2 / (η₂ * φ)) -
              (2 * δ / (η₂ * κ) + 1) * D))).card : ℝ) ≤
          (1 + 2 * δ / (η₂ * κ)) * (2 : ℝ) ^ (-D) * Fintype.card Y) := by
  classical
  have hM0 : (0 : ℝ) < Fintype.card X := by
    by_contra h
    have : κ * Fintype.card X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ.le (not_lt.1 h)
    linarith
  obtain ⟨part, mk, dep, h⟩ := exists_marked_partition_aux H η₂ κ φ hη₂ hκM hφ
    (Finset.univ : Finset Y).card Finset.univ rfl ∅ 0 (Fintype.card Y : ℝ)
    (fun y _ => by simp) (by simp) (Nat.cast_nonneg _)
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h
  have hpart1 : ∀ y, y ∈ part y := fun y => (c1 y (Finset.mem_univ y)).1
  have hpart2 : ∀ y, ∀ y' ∈ part y, part y' = part y :=
    fun y y' hy' => (c2 y (Finset.mem_univ y) y' hy').1
  have hδ0 : Y → 0 ≤ δ := fun y => by
    have h1 := hdeg y
    have h0 : (0 : ℝ) ≤ (colSet H y).card := Nat.cast_nonneg _
    by_contra hneg
    have : δ * Fintype.card X < 0 := mul_neg_of_neg_of_pos (not_le.1 hneg) hM0
    linarith
  -- the depth of every vertex is at most `ν`
  have hdep : ∀ y, (dep y : ℝ) ≤ 2 * δ / (η₂ * κ) := by
    intro y
    have h1 := (c3 y (Finset.mem_univ y)).2.2.1
    have h2 : ((colSet H y ∩ mk y).card : ℝ) ≤ (colSet H y).card := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    have h3 := hdeg y
    rw [le_div_iff₀ (mul_pos hη₂ hκ)]
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_pos (sub_pos.2 hcon) hM0]
  refine ⟨part, fun y => mk y ∪ univ.filter (fun x' =>
    η₂ / 8 * ((part y).card : ℝ) ≤ ((rowSet H x' ∩ part y).card : ℝ)), hpart1, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · -- the partition
    intro y y' hy'
    obtain ⟨e1, e2, -⟩ := c2 y (Finset.mem_univ y) y' hy'
    refine ⟨e1, ?_⟩
    simp only [e1, e2]
  · -- (a)
    intro y C hC hφC
    refine lt_of_le_of_lt (Nat.cast_le.2 (Finset.card_le_card ?_))
      (c4 y (Finset.mem_univ y) C hC hφC)
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    rw [Finset.mem_union, not_or, Finset.mem_filter] at hx
    refine ⟨Finset.mem_univ _, hx.2.1.1, ?_, hx.2.2⟩
    have h1 := hx.2.1.2
    simp only [Finset.mem_univ, true_and, not_le] at h1
    exact h1
  · -- (b), first part
    intro y x hx
    rw [Finset.mem_union, not_or, Finset.mem_filter] at hx
    have h1 := hx.2
    simp only [Finset.mem_univ, true_and, not_le] at h1
    exact h1
  · -- (b), second part
    intro y
    have hδ := hδ0 y
    have hcard1 : ((mk y).card : ℝ) ≤ 2 * δ / (η₂ * κ) * (κ * Fintype.card X + 1) := by
      have h1 := (c3 y (Finset.mem_univ y)).2.2.2
      have h2 : ((mk y).card : ℝ) ≤ (dep y : ℝ) * (⌈κ * (Fintype.card X : ℝ)⌉₊ : ℝ) := by
        exact_mod_cast h1
      have h3 : (⌈κ * (Fintype.card X : ℝ)⌉₊ : ℝ) ≤ κ * Fintype.card X + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have h4 : (0 : ℝ) ≤ ⌈κ * (Fintype.card X : ℝ)⌉₊ := Nat.cast_nonneg _
      exact h2.trans (mul_le_mul (hdep y) h3 h4 (le_trans (Nat.cast_nonneg _) (hdep y)))
    have hcard2 : ((univ.filter (fun x' => η₂ / 8 * ((part y).card : ℝ) ≤
        ((rowSet H x' ∩ part y).card : ℝ))).card : ℝ) ≤ 8 * δ / η₂ * Fintype.card X := by
      have hTpos : (0 : ℝ) < (part y).card := by
        exact_mod_cast Finset.card_pos.2 ⟨y, hpart1 y⟩
      have h1 : ∑ x, ((rowSet H x ∩ part y).card : ℝ) =
          ∑ y' ∈ part y, ((colSet H y' ∩ univ).card : ℝ) := by
        exact_mod_cast sum_card_rowSet_inter H univ (part y)
      have h2 : ∑ y' ∈ part y, ((colSet H y' ∩ univ).card : ℝ) ≤
          (part y).card * (δ * Fintype.card X) := by
        calc ∑ y' ∈ part y, ((colSet H y' ∩ univ).card : ℝ)
            ≤ ∑ _y' ∈ part y, δ * (Fintype.card X : ℝ) :=
              Finset.sum_le_sum fun y' _ => by
                rw [Finset.inter_univ]
                exact hdeg y'
          _ = (part y).card * (δ * Fintype.card X) := by rw [Finset.sum_const, nsmul_eq_mul]
      have h3 : ((univ.filter (fun x' => η₂ / 8 * ((part y).card : ℝ) ≤
          ((rowSet H x' ∩ part y).card : ℝ))).card : ℝ) * (η₂ / 8 * (part y).card) ≤
          ∑ x, ((rowSet H x ∩ part y).card : ℝ) := by
        calc ((univ.filter (fun x' => η₂ / 8 * ((part y).card : ℝ) ≤
              ((rowSet H x' ∩ part y).card : ℝ))).card : ℝ) * (η₂ / 8 * (part y).card)
            = ∑ _x ∈ univ.filter (fun x' => η₂ / 8 * ((part y).card : ℝ) ≤
                ((rowSet H x' ∩ part y).card : ℝ)), η₂ / 8 * ((part y).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ univ.filter (fun x' => η₂ / 8 * ((part y).card : ℝ) ≤
                ((rowSet H x' ∩ part y).card : ℝ)), ((rowSet H x ∩ part y).card : ℝ) :=
              Finset.sum_le_sum fun x hx => (Finset.mem_filter.1 hx).2
          _ ≤ ∑ x, ((rowSet H x ∩ part y).card : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun _ _ _ => Nat.cast_nonneg _
      rw [show 8 * δ / η₂ * (Fintype.card X : ℝ) = 8 * δ * Fintype.card X / η₂ by ring,
        le_div_iff₀ hη₂]
      by_contra hcon
      rw [not_le] at hcon
      nlinarith [mul_pos (sub_pos.2 hcon) hTpos]
    have h5 := (Nat.cast_le (α := ℝ)).2 (Finset.card_union_le (mk y)
      (univ.filter (fun x' => η₂ / 8 * ((part y).card : ℝ) ≤
        ((rowSet H x' ∩ part y).card : ℝ))))
    push_cast at h5
    have h6 : 2 * δ / (η₂ * κ) * (κ * Fintype.card X + 1) + 8 * δ / η₂ * Fintype.card X =
        10 * δ / η₂ * Fintype.card X + 2 * δ / (η₂ * κ) := by
      have := hη₂.ne'
      have := hκ.ne'
      field_simp
      ring
    exact h5.trans (by linarith)
  · -- (c)
    intro x
    have hsub : univ.filter (fun y => x ∈ mk y ∪ univ.filter (fun x' =>
        η₂ / 8 * ((part y).card : ℝ) ≤ ((rowSet H x' ∩ part y).card : ℝ))) ⊆
        univ.filter (fun y => x ∈ mk y) ∪ univ.filter (fun y =>
          η₂ / 8 * ((part y).card : ℝ) ≤ ((rowSet H x ∩ part y).card : ℝ)) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hy ⊢
      exact hy
    have h1 : ((univ.filter (fun y => x ∈ mk y)).card : ℝ) ≤ 2 / η₂ * (rowSet H x).card := by
      refine (c5 x (Finset.notMem_empty x)).trans ?_
      have h7 : ((rowSet H x ∩ univ.filter (fun y => x ∈ mk y)).card : ℝ) ≤
          (rowSet H x).card := by
        exact_mod_cast Finset.card_le_card Finset.inter_subset_left
      exact mul_le_mul_of_nonneg_left h7 (by positivity)
    have h2 : ((univ.filter (fun y => η₂ / 8 * ((part y).card : ℝ) ≤
        ((rowSet H x ∩ part y).card : ℝ))).card : ℝ) ≤ 8 / η₂ * (rowSet H x).card := by
      have hsum := sum_card_inter_part_div part hpart1 hpart2 (rowSet H x)
      have h3 : ((univ.filter (fun y => η₂ / 8 * ((part y).card : ℝ) ≤
          ((rowSet H x ∩ part y).card : ℝ))).card : ℝ) * (η₂ / 8) ≤
          ∑ y, ((rowSet H x ∩ part y).card : ℝ) / (part y).card := by
        calc ((univ.filter (fun y => η₂ / 8 * ((part y).card : ℝ) ≤
              ((rowSet H x ∩ part y).card : ℝ))).card : ℝ) * (η₂ / 8)
            = ∑ _y ∈ univ.filter (fun y => η₂ / 8 * ((part y).card : ℝ) ≤
                ((rowSet H x ∩ part y).card : ℝ)), η₂ / 8 := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ y ∈ univ.filter (fun y => η₂ / 8 * ((part y).card : ℝ) ≤
                ((rowSet H x ∩ part y).card : ℝ)),
                ((rowSet H x ∩ part y).card : ℝ) / (part y).card := by
              refine Finset.sum_le_sum fun y hy => ?_
              have hpos : (0 : ℝ) < (part y).card := by
                exact_mod_cast Finset.card_pos.2 ⟨y, hpart1 y⟩
              rw [le_div_iff₀ hpos]
              exact (Finset.mem_filter.1 hy).2
          _ ≤ ∑ y, ((rowSet H x ∩ part y).card : ℝ) / (part y).card :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun _ _ _ => by positivity
      rw [hsum] at h3
      rw [show (8 : ℝ) / η₂ * (rowSet H x).card = 8 * (rowSet H x).card / η₂ by ring,
        le_div_iff₀ hη₂]
      linarith
    have h4 := (Nat.cast_le (α := ℝ)).2
      ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
    push_cast at h4
    have h8 : (10 : ℝ) / η₂ * (rowSet H x).card =
        2 / η₂ * (rowSet H x).card + 8 / η₂ * (rowSet H x).card := by ring
    linarith
  · -- (d)
    intro D hD
    have hd0 : (0 : ℝ) < (2 : ℝ) ^ (-D) := Real.rpow_pos_of_pos two_pos _
    have hd1 : (2 : ℝ) ^ (-D) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
    have h6 := c6 ((2 : ℝ) ^ (-D)) hd0 hd1
    simp only [Nat.sub_zero, Nat.cast_zero, sub_zero, Finset.card_univ] at h6
    by_cases hY : IsEmpty Y
    · simp
    · rw [not_isEmpty_iff] at hY
      obtain ⟨y₀⟩ := hY
      have hδ := hδ0 y₀
      have hν0 : 0 ≤ 2 * δ / (η₂ * κ) := by positivity
      have hq0 : 0 < η₂ * φ / 2 * (2 : ℝ) ^ (-D) := by positivity
      have hq1 : η₂ * φ / 2 * (2 : ℝ) ^ (-D) ≤ 1 := by
        have h1 : η₂ * φ ≤ 1 / 4 * (1 / 2) := mul_le_mul hη₂' hφ' hφ.le (by norm_num)
        have h2 : η₂ * φ / 2 * (2 : ℝ) ^ (-D) ≤ 1 * 1 :=
          mul_le_mul (by linarith) hd1 hd0.le (by norm_num)
        linarith
      have hlog : (2 : ℝ) ^ (-Real.logb 2 (2 / (η₂ * φ))) = η₂ * φ / 2 := by
        rw [Real.rpow_neg two_pos.le, Real.rpow_logb two_pos (by norm_num) (by positivity),
          inv_div]
      have hqd : η₂ * φ / 2 * (2 : ℝ) ^ (-D) =
          (2 : ℝ) ^ (-Real.logb 2 (2 / (η₂ * φ)) - D) := by
        rw [sub_eq_add_neg, Real.rpow_add two_pos, hlog]
      have hpow : (2 : ℝ) ^ (-(2 * δ / (η₂ * κ)) * Real.logb 2 (2 / (η₂ * φ)) -
          (2 * δ / (η₂ * κ) + 1) * D) =
          (2 : ℝ) ^ (-D) * (η₂ * φ / 2 * (2 : ℝ) ^ (-D)) ^ (2 * δ / (η₂ * κ)) := by
        rw [hqd, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
        congr 1
        ring
      have hthr : ∀ y, (Fintype.card Y : ℝ) *
          (2 : ℝ) ^ (-(2 * δ / (η₂ * κ)) * Real.logb 2 (2 / (η₂ * φ)) -
            (2 * δ / (η₂ * κ) + 1) * D) ≤
          (2 : ℝ) ^ (-D) * (η₂ * φ / 2 * (2 : ℝ) ^ (-D)) ^ (dep y) * Fintype.card Y := by
        intro y
        rw [hpow]
        have hmono : (η₂ * φ / 2 * (2 : ℝ) ^ (-D)) ^ (2 * δ / (η₂ * κ)) ≤
            (η₂ * φ / 2 * (2 : ℝ) ^ (-D)) ^ (dep y) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (hdep y)
        have hY0 : (0 : ℝ) ≤ Fintype.card Y := Nat.cast_nonneg _
        calc (Fintype.card Y : ℝ) *
              ((2 : ℝ) ^ (-D) * (η₂ * φ / 2 * (2 : ℝ) ^ (-D)) ^ (2 * δ / (η₂ * κ)))
            = (2 : ℝ) ^ (-D) * (η₂ * φ / 2 * (2 : ℝ) ^ (-D)) ^ (2 * δ / (η₂ * κ)) *
                Fintype.card Y := by ring
          _ ≤ (2 : ℝ) ^ (-D) * (η₂ * φ / 2 * (2 : ℝ) ^ (-D)) ^ (dep y) * Fintype.card Y :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono hd0.le) hY0
      have hsumdep : ∑ y, (dep y : ℝ) ≤ 2 * δ / (η₂ * κ) * Fintype.card Y := by
        calc ∑ y, (dep y : ℝ) ≤ ∑ _y : Y, 2 * δ / (η₂ * κ) :=
              Finset.sum_le_sum fun y _ => hdep y
          _ = 2 * δ / (η₂ * κ) * Fintype.card Y := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              ring
      have hmin : min (Fintype.card Y : ℝ) ((2 : ℝ) ^ (-D) * Fintype.card Y) ≤
          (2 : ℝ) ^ (-D) * Fintype.card Y := min_le_right _ _
      have hcardle : ((univ.filter (fun y => ((part y).card : ℝ) ≤ Fintype.card Y *
          (2 : ℝ) ^ (-(2 * δ / (η₂ * κ)) * Real.logb 2 (2 / (η₂ * φ)) -
            (2 * δ / (η₂ * κ) + 1) * D))).card : ℝ) ≤
          ((univ.filter (fun y => ((part y).card : ℝ) ≤
            (2 : ℝ) ^ (-D) * (η₂ * φ / 2 * (2 : ℝ) ^ (-D)) ^ (dep y) *
              Fintype.card Y)).card : ℝ) := by
        refine Nat.cast_le.2 (Finset.card_le_card ?_)
        intro y hy
        rw [Finset.mem_filter] at hy ⊢
        exact ⟨hy.1, hy.2.trans (hthr y)⟩
      have h7 := mul_le_mul_of_nonneg_left hsumdep hd0.le
      have h8 : (1 + 2 * δ / (η₂ * κ)) * (2 : ℝ) ^ (-D) * Fintype.card Y =
          (2 : ℝ) ^ (-D) * Fintype.card Y +
            (2 : ℝ) ^ (-D) * (2 * δ / (η₂ * κ) * Fintype.card Y) := by ring
      linarith

end Decomposition

end Erdos1035Attempt

#print axioms Erdos1035Attempt.exists_dense_subgraph
#print axioms Erdos1035Attempt.exists_marked_partition_aux
#print axioms Erdos1035Attempt.exists_marked_partition
