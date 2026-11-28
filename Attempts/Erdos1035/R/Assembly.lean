import E1035.Main
import E1035.Regions
import E1035.Pools
import E1035.Combine

/-!
# Theorem R: the labelling property from the numerical conditions

This is a part of the assembly of Theorem R (`POLYNOMIAL_BOUND.md`). It is not checked on its
own: it imports files of this folder that are compiled separately. See `README.md`.

The structure `NumCond` lists the numerical conditions that the proof of Theorem R uses in
dimension `m`. The theorem `labellingProperty_of_numCond` joins Steps 1–7: under these conditions
the labelling property `LabellingProperty δ m` holds. The conditions themselves are not proved
here.
-/

namespace Erdos1035Attempt

open Finset

section Assembly

theorem card_filter_fst_eq_card_rowSet {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (H : Finset (X × Y)) (x : X) :
    (H.filter (fun p => p.1 = x)).card = (rowSet H x).card := by
  refine Finset.card_bij' (fun p _ => p.2) (fun y _ => (x, y)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [← hp.2]
    exact hp.1
  · intro y hy
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hy).2, rfl⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    exact Prod.ext hp.2.symm rfl
  · intro y _
    rfl

theorem card_filter_snd_eq_card_colSet {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (H : Finset (X × Y)) (y : Y) :
    (H.filter (fun p => p.2 = y)).card = (colSet H y).card := by
  refine Finset.card_bij' (fun p _ => p.1) (fun x _ => (x, y)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [← hp.2]
    exact hp.1
  · intro x hx
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).2, rfl⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    exact Prod.ext rfl hp.2.symm
  · intro x _
    rfl

theorem neg_two_sq_div_le (x a Δ Δ' : ℝ) (ha : 0 ≤ a) (hax : a ≤ x) (hΔ : 0 < Δ)
    (hΔ' : Δ ≤ Δ') : -2 * x ^ 2 / Δ ≤ -2 * a ^ 2 / Δ' := by
  have hΔ'pos : 0 < Δ' := lt_of_lt_of_le hΔ hΔ'
  have h1 : a ^ 2 ≤ x ^ 2 := by nlinarith
  have h2 : a ^ 2 / Δ' ≤ x ^ 2 / Δ := by
    rw [div_le_div_iff₀ hΔ'pos hΔ]
    exact mul_le_mul h1 hΔ' hΔ.le (sq_nonneg x)
  have e1 : -2 * x ^ 2 / Δ = -2 * (x ^ 2 / Δ) := by ring
  have e2 : -2 * a ^ 2 / Δ' = -2 * (a ^ 2 / Δ') := by ring
  rw [e1, e2]
  linarith

/-- The bound for the probability of the bad event of a part in terms of its sizes `N` and `N'`
only. -/
noncomputable def partBound (m b N N' w₀ w₁ : ℕ) (μ t : ℝ) : ℝ :=
  N' * Real.exp (-(((1 - μ) ^ (m + 1)) ^ 2 * N') / (8 * ((b : ℝ) + 1) * ((m : ℝ) + 1) ^ 2)) +
    (N.choose w₀ : ℝ) * Real.exp (-(N' : ℝ) / (128 * ((b : ℝ) + 1) * ((m : ℝ) + 1) ^ 2)) +
    (N.choose w₁ : ℝ) * Real.exp (-((N : ℝ) / 2 * Real.exp (-1.39 * t)) ^ 2 /
      (8 * ((b : ℝ) + 1) * N' * ((m : ℝ) + 1) ^ 2))

theorem badPartBound_le_partBound {m b : ℕ} (hb : b ≤ m) (Q : Finset (Fin b → Bool))
    (hQ : Q.Nonempty) (N N' nTc w₀ w₁ : ℕ) (μ t ε₂ ε₃ : ℝ) (hR : (region hb Q).card = N')
    (hN' : 0 < N') (hnTc : nTc ≤ N) (hμ1 : μ ≤ 1) (hε₂ : ε₂ ≤ 1 / 8)
    (hε₃ : ε₃ * N' ≤ (N : ℝ) / 4 * Real.exp (-1.39 * t)) :
    badPartBound hb Q N' nTc w₀ w₁ ((N' : ℝ) / 2 * (1 - μ) ^ (m + 1))
      ((N : ℝ) / 2 * Real.exp (-1.39 * t)) ε₂ ε₃ ((1 - μ) ^ (m + 1)) ≤
      partBound m b N N' w₀ w₁ μ t := by
  have hRc : ((region hb Q).card : ℝ) = N' := by exact_mod_cast hR
  have hN'pos : (0 : ℝ) < N' := by exact_mod_cast hN'
  have hbpos : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hΔpos := concDenom_pos hb Q hQ
  have hΔle : concDenom hb Q ≤ ((b : ℝ) + 1) * N' * (2 * ((m : ℝ) + 1)) ^ 2 := by
    unfold concDenom
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h := card_region_nearCells_le hb Q
    rw [hR] at h
    exact_mod_cast h
  have hε₄ : (0 : ℝ) ≤ (1 - μ) ^ (m + 1) := pow_nonneg (by linarith) _
  have he : (0 : ℝ) < Real.exp (-1.39 * t) := Real.exp_pos _
  unfold badPartBound partBound
  rw [hRc]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg _)
    refine le_trans (neg_two_sq_div_le _ _ _ _ ?_ (le_refl _) hΔpos hΔle) (le_of_eq ?_)
    · have := mul_nonneg hε₄ hN'pos.le
      linarith
    · field_simp
      ring
  · refine mul_le_mul (by exact_mod_cast Nat.choose_le_choose w₀ hnTc) (Real.exp_le_exp.2 ?_)
      (Real.exp_pos _).le (Nat.cast_nonneg _)
    refine le_trans (neg_two_sq_div_le _ ((N' : ℝ) / 8) _ _ (by positivity) ?_ hΔpos hΔle)
      (le_of_eq ?_)
    · have := mul_le_mul_of_nonneg_right hε₂ hN'pos.le
      linarith
    · field_simp
      ring
  · refine mul_le_mul (by exact_mod_cast Nat.choose_le_choose w₁ hnTc) (Real.exp_le_exp.2 ?_)
      (Real.exp_pos _).le (Nat.cast_nonneg _)
    refine le_trans (neg_two_sq_div_le _ ((N : ℝ) / 2 * Real.exp (-1.39 * t) / 2) _ _
      (by positivity) ?_ hΔpos hΔle) (le_of_eq ?_)
    · linarith
    · field_simp
      ring

/-- **The numerical conditions of the proof of Theorem R in dimension `m`.** The parameters are
those of `POLYNOMIAL_BOUND.md`: `b` coordinates define a cell, `b₂` gives the size of a big part,
`a₀`, `z₁`, `z₂` are used for the pools, `r` is the number of heavy steps, `ε` bounds the change
of a part by the allocation, and `p`, `xmax` are the bounds for the bad events. -/
structure NumCond (m b b₂ a₀ z₁ z₂ r : ℕ) (δ μ κ κ' κ₁ η₂ φ t σ D ε p xmax : ℝ) : Prop where
  hb : b ≤ m
  hm : 2 ≤ m
  hδ : 0 ≤ δ
  hη₂ : 0 < η₂
  hη₂' : η₂ ≤ 1 / 4
  hκ' : 0 < κ'
  hκ'M : 1 ≤ κ' * 2 ^ m
  hφ : 0 < φ
  hD : 0 ≤ D
  hσ0 : 0 ≤ σ
  hσ : (1 + 2 * δ / (η₂ / 16 * κ')) * (2 : ℝ) ^ (-D) ≤ σ
  hthr : (2 : ℝ) ^ b₂ * 2 ^ (m - b) ≤ 2 ^ m *
    (2 : ℝ) ^ (-(2 * δ / (η₂ / 16 * κ')) * Real.logb 2 (2 / (η₂ / 16 * (η₂ * φ / 2))) -
      (2 * δ / (η₂ / 16 * κ') + 1) * D)
  hκ : 0 < κ
  hF3a : ((b : ℝ) + 1) * (10 * δ / (η₂ / 16) * 2 ^ m + 2 * δ / (η₂ / 16 * κ')) ≤ 2 ^ m / 4
  hF3b : ((b : ℝ) + 1) * ((1 + ε) * (10 / (η₂ / 16) * (δ * 2 ^ m))) ≤ 2 ^ m / 4
  hz1a : 8.2 * δ * 2 ^ (m - b) ≤ z₁
  hz1b : 50 * z₁ ≤ 2 ^ m
  hz2a : 8.2 * κ' * 2 ^ (m - b) ≤ z₂
  hz2b : 50 * z₂ ≤ 2 ^ m
  hz2c : ∀ c : ℕ, c < z₂ → (c : ℝ) < η₂ / 16 * κ * 2 ^ (m - b)
  hsum : (2 : ℝ) ^ m * 2 ^ b * (1 / 2) ^ (z₁ / 2) +
    2 ^ m * 2 ^ b * (2 ^ m) ^ a₀ * (1 / 2) ^ (z₂ / 2) < 1
  hsample : (2 : ℝ) ^ m * Real.exp (-(η₂ * a₀) / 24) < 1
  hμ : 0 < μ
  hμ1 : μ ≤ 1
  hκ₁ : 0 ≤ κ₁
  hη₂r : 2 * ((r : ℝ) + 1) * η₂ ≤ 1
  ht : μ * (m + 1 : ℕ) ≤ t
  hεdef : 2 * σ + 2 * (1 / 2 ^ b₂) ≤ ε
  hε16 : ε ≤ 1 / 16
  hεt : ε ≤ Real.exp (-t)
  hz₁ : (z₁ : ℝ) ≤ μ * (2 ^ (m - b) - m)
  hκs : κ * 2 ^ (m - b) ≤ κ₁ * (2 ^ (m - b) - m)
  hφt : φ ≤ Real.exp (-5.39 * t) / 2
  hrη : 1 / 2 + ((r : ℝ) + 1) * (η₂ / 16 / 8) + ε ≤ 1
  hr4 : (r : ℝ) * (4 * (η₂ / 16 / 8)) ≤ 1 / 2
  hp0 : 0 ≤ p
  hp : killBound (m + 1) r μ κ₁ t ≤ p
  h8 : killBound (m + 1) 0 μ κ₁ t ≤ 1 / 8
  hx : 0 ≤ xmax
  hN2 : 4 * ((m : ℝ) + 1) ^ 2 * p + ((b : ℝ) + 1) ^ 2 * xmax ≤ 1 / 2
  hN3 : (2 : ℝ) ^ b * xmax ≤ 1 / 4
  hpart : ∀ N N' : ℕ, (2 : ℝ) ^ b₂ * 2 ^ (m - b) < N → (N : ℝ) ≤ 2 ^ m →
    (1 - ε) * (N : ℝ) ≤ N' → (N' : ℝ) ≤ (1 + ε) * N →
    2 * (⌈Real.exp (-t) * N⌉₊ : ℝ) ≤ (N' : ℝ) / 2 * (1 - μ) ^ (m + 1) ∧
    6 * ⌈Real.exp (-t) * N⌉₊ ≤ N' ∧
    3 * ⌈Real.exp (-4 * t) * N⌉₊ ≤ N' ∧
    (2 : ℝ) ^ m * Real.exp (-2 * (0.8 * (η₂ / 16 / 8) *
      (⌈Real.exp (-4 * t) * N⌉₊ : ℝ)) ^ 2 / (⌈Real.exp (-4 * t) * N⌉₊ : ℝ)) < 1 ∧
    p * N' ≤ (N : ℝ) / 4 * Real.exp (-1.39 * t) ∧
    Real.exp (4 * p * ((b : ℝ) + 1) ^ 2 * N' + 1 / 2) *
      partBound m b N N' ⌈Real.exp (-t) * N⌉₊ ⌈Real.exp (-4 * t) * N⌉₊ μ t ≤ xmax

/-- **Steps 1–7.** Under the numerical conditions, the labelling property holds in dimension
`m` with density `δ`. -/
theorem labellingProperty_of_numCond {m b b₂ a₀ z₁ z₂ r : ℕ}
    {δ μ κ κ' κ₁ η₂ φ t σ D ε p xmax : ℝ}
    (h : NumCond m b b₂ a₀ z₁ z₂ r δ μ κ κ' κ₁ η₂ φ t σ D ε p xmax) :
    LabellingProperty δ m := by
  classical
  intro H hrow hcol
  have hdegX : ∀ x, ((rowSet H x).card : ℝ) ≤ δ * 2 ^ m := fun x => by
    rw [← card_filter_fst_eq_card_rowSet]
    exact hrow x
  have hdegY : ∀ y, ((colSet H y).card : ℝ) ≤ δ * 2 ^ m := fun y => by
    rw [← card_filter_snd_eq_card_colSet]
    exact hcol y
  have hδ := h.hδ
  have hη₂ := h.hη₂
  have hκ' := h.hκ'
  have hφ := h.hφ
  have hσ0 := h.hσ0
  have ht0 : 0 < t := lt_of_lt_of_le (mul_pos h.hμ (by positivity)) h.ht
  have hb₂pos : (0 : ℝ) < 1 / 2 ^ b₂ := by positivity
  have hε0 : 0 ≤ ε := le_trans (by positivity) h.hεdef
  have hσ' : σ ≤ 1 / 2 := by
    have := h.hεdef
    have := h.hε16
    linarith
  have hφ12 : φ ≤ 1 / 2 := by
    have h1 : Real.exp (-5.39 * t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have := h.hφt
    linarith
  have hφR : η₂ * φ / 2 ≤ 1 / 2 := by
    have h1 := mul_le_mul h.hη₂' hφ12 hφ.le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    linarith
  -- Steps 1 and 2: the parts, their exceptional sets and the cells
  obtain ⟨bigs, Ex, T', Q, hbigdisj, hbig, hM1, hM2, hExcard, hM3, hT'disj, -, hT'card,
      hQdisj, hQcover, hloss, hgain⟩ :=
    exists_regions m b b₂ h.hb H δ (η₂ / 16) κ' (η₂ * φ / 2) σ D (by linarith)
      (by linarith [h.hη₂']) hκ' h.hκ'M (by positivity) hφR h.hD hσ0 hσ' hdegY h.hσ h.hthr
  have hTposR : ∀ T ∈ bigs, (0 : ℝ) < T.card := fun T hT =>
    lt_trans (by positivity) (hbig T hT)
  have hTpos : ∀ T ∈ bigs, 0 < T.card := fun T hT => by exact_mod_cast hTposR T hT
  have hloss' : ∀ T ∈ bigs, ((T \ T' T).card : ℝ) ≤ ε * T.card := by
    intro T hT
    refine (hloss T hT).trans (mul_le_mul_of_nonneg_right ?_ (hTposR T hT).le)
    have := h.hεdef
    linarith
  have hgain' : ∀ T ∈ bigs, ((T' T \ T).card : ℝ) ≤ ε * T.card := fun T hT =>
    (hgain T hT).trans (mul_le_mul_of_nonneg_right h.hεdef (hTposR T hT).le)
  have hT'size : ∀ T ∈ bigs, ((T' T).card : ℝ) ≤ (1 + ε) * T.card := by
    intro T hT
    have h1 := Finset.card_sdiff_add_card_inter (T' T) T
    have h1' : ((T' T \ T).card : ℝ) + ((T' T ∩ T).card : ℝ) = (T' T).card := by
      exact_mod_cast h1
    have h2 : ((T' T ∩ T).card : ℝ) ≤ T.card := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have := hgain' T hT
    linarith
  have hT'low : ∀ T ∈ bigs, (1 - ε) * (T.card : ℝ) ≤ (T' T).card := by
    intro T hT
    have h1 := Finset.card_sdiff_add_card_inter T (T' T)
    have h1' : ((T \ T' T).card : ℝ) + ((T ∩ T' T).card : ℝ) = T.card := by exact_mod_cast h1
    have h2 : ((T ∩ T' T).card : ℝ) ≤ (T' T).card := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have := hloss' T hT
    linarith
  have hT'pos : ∀ T ∈ bigs, 0 < (T' T).card := by
    intro T hT
    have h1 := hT'low T hT
    have h2 := hTposR T hT
    have h3 := h.hε16
    have h4 : (0 : ℝ) < (T' T).card := by nlinarith
    exact_mod_cast h4
  have hQne : ∀ T ∈ bigs, (Q T).Nonempty := by
    intro T hT
    refine Finset.card_pos.1 (Nat.pos_of_ne_zero fun h0 => ?_)
    have h1 := hT'pos T hT
    rw [hT'card T hT, h0, zero_mul] at h1
    exact lt_irrefl _ h1
  -- Step 3: the pools
  obtain ⟨F, hP0, hP1, hC4⟩ := exists_pools m b a₀ z₁ z₂ h.hb h.hm H bigs Ex T' Q δ η₂ κ κ' φ ε
    (10 * δ / (η₂ / 16) * 2 ^ m + 2 * δ / (η₂ / 16 * κ')) (10 / (η₂ / 16) * (δ * 2 ^ m))
    hη₂ h.hκ hκ'.le hε0 (by positivity) hbigdisj
    (fun T hT => Finset.card_pos.1 (hTpos T hT)) hM1 hExcard
    (fun x => (hM3 x).trans (mul_le_mul_of_nonneg_left (hdegX x) (by positivity))) hQdisj
    hT'card hT'size hdegY h.hF3a h.hF3b h.hz1a h.hz1b h.hz2a h.hz2b h.hz2c h.hsum h.hsample
  -- the number of the parts
  have hbigscard : (bigs.card : ℝ) ≤ 2 ^ b := by
    have h1 : bigs.card ≤ (bigs.biUnion Q).card := by
      rw [Finset.card_biUnion hQdisj, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun T hT => Finset.card_pos.2 (hQne T hT)
    have h2 : (bigs.biUnion Q).card ≤ 2 ^ b := by
      refine (Finset.card_le_univ _).trans (le_of_eq ?_)
      simp
    exact_mod_cast h1.trans h2
  -- the numerical conditions for the parts
  have hpartk := fun k : {T // T ∈ bigs} => h.hpart k.1.card (T' k.1).card (hbig k.1 k.2)
    (by
      have h1 := Finset.card_le_univ k.1
      rw [Fintype.card_fin] at h1
      exact_mod_cast h1)
    (hT'low k.1 k.2) (hT'size k.1 k.2)
  -- Steps 4–7
  obtain ⟨σ', g, hginj, hfree⟩ := exists_free_labelling (κ := {T // T ∈ bigs}) h.hb H F
    (fun k => k.1) (fun k => T' k.1) (fun k => Ex k.1) (fun k => Q k.1)
    (fun k => ⌈Real.exp (-t) * (k.1.card : ℝ)⌉₊) (fun k => ⌈Real.exp (-4 * t) * (k.1.card : ℝ)⌉₊)
    r z₁ μ κ κ₁ η₂ (η₂ / 16 / 8) φ t ε p xmax
    (fun k k' hne => hQdisj k.1 k.2 k'.1 k'.2 fun heq => hne (Subtype.ext heq))
    (fun q => by
      have hq : q ∈ bigs.biUnion Q := by
        rw [hQcover]
        exact Finset.mem_univ q
      obtain ⟨T, hT, hqT⟩ := Finset.mem_biUnion.1 hq
      exact ⟨⟨T, hT⟩, hqT⟩)
    (fun k => hQne k.1 k.2)
    (fun k k' hne => hT'disj k.1 k.2 k'.1 k'.2 fun heq => hne (Subtype.ext heq))
    (fun k => hT'card k.1 k.2) (fun k => hloss' k.1 k.2) (fun k => hgain' k.1 k.2)
    (fun k => hTpos k.1 k.2) (fun k u hu => hP0 u k.1 k.2 hu) hP1 (fun k => hC4 k.1 k.2)
    (fun k x hx => hM2 k.1 k.2 x hx) h.hμ h.hμ1 h.hκ₁ hη₂.le h.hη₂' h.hη₂r h.ht (by positivity)
    h.hε16 h.hεt h.hz₁ h.hκs h.hφt h.hrη h.hr4 h.hp0 h.hp h.h8 h.hx h.hN2
    (by
      rw [Fintype.card_coe]
      exact (mul_le_mul_of_nonneg_right hbigscard h.hx).trans h.hN3)
    (fun k => Nat.le_ceil _) (fun k => Nat.le_ceil _)
    (fun k => (hpartk k).1) (fun k => (hpartk k).2.1) (fun k => (hpartk k).2.2.1)
    (fun k => (hpartk k).2.2.2.1)
    (fun k => by
      have h5 := (hpartk k).2.2.2.2.1
      have h6 : (0 : ℝ) ≤ (k.1.card : ℝ) * Real.exp (-1.39 * t) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
      linarith)
    (fun k => by
      have hall := hpartk k
      have hR : (region h.hb (Q k.1)).card = (T' k.1).card := by
        rw [card_region, hT'card k.1 k.2]
      have hRc : ((region h.hb (Q k.1)).card : ℝ) = ((T' k.1).card : ℝ) := by
        exact_mod_cast hR
      have hle := badPartBound_le_partBound h.hb (Q k.1) (hQne k.1 k.2) k.1.card
        (T' k.1).card (k.1 ∩ T' k.1).card ⌈Real.exp (-t) * (k.1.card : ℝ)⌉₊
        ⌈Real.exp (-4 * t) * (k.1.card : ℝ)⌉₊ μ t (killBound (m + 1) 0 μ κ₁ t)
        (killBound (m + 1) r μ κ₁ t) hR (hT'pos k.1 k.2)
        (Finset.card_le_card Finset.inter_subset_left) h.hμ1 h.h8
        ((mul_le_mul_of_nonneg_right h.hp (Nat.cast_nonneg _)).trans hall.2.2.2.2.1)
      rw [hRc]
      exact (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans hall.2.2.2.2.2)
  exact ⟨σ', g, σ'.injective, hginj, hfree⟩

end Assembly

end Erdos1035Attempt

#print axioms Erdos1035Attempt.labellingProperty_of_numCond
