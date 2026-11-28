import E1035.Matching

/-!
# Theorem R, Steps 4–7 combined

This is a part of the assembly of Theorem R (`POLYNOMIAL_BOUND.md`). It is not checked on its
own: it imports files of this folder that are compiled separately. See `README.md`.

The theorem `exists_free_labelling` joins Claim 5 (`Places.lean`), Claim 6 (`BadEvents.lean`),
the local lemma (`LocalLemma.lean`) and Lemma H (`Matching.lean`). Its hypotheses are the
properties of the parts and the pools from Steps 1–3 and a list of numerical conditions. Its
conclusion is the labelling form (LAB) for the given set `H` of pairs.
-/

namespace Erdos1035Attempt

open Finset

section Combine

variable {m b : ℕ}

/-- The bound of Claim 6 for the probability of the bad event of a part: one term for each of the
events G², G³ and G⁴. -/
noncomputable def badPartBound (hb : b ≤ m) (Q : Finset (Fin b → Bool)) (nT' nTc w₀ w₁ : ℕ)
    (dstar mstar ε₂ ε₃ ε₄ : ℝ) : ℝ :=
  nT' * Real.exp (-2 * (ε₄ * (region hb Q).card - dstar) ^ 2 / concDenom hb Q) +
    (nTc.choose w₀ : ℝ) * Real.exp
      (-2 * ((region hb Q).card / 4 - ε₂ * (region hb Q).card) ^ 2 / concDenom hb Q) +
    (nTc.choose w₁ : ℝ) * Real.exp
      (-2 * (mstar - ε₃ * (region hb Q).card) ^ 2 / concDenom hb Q)

open scoped Classical in
/-- **Steps 4–7.** The parts are indexed by `κ`. The part `k` has the set `Tk k` of vertices of
`Y`, the set `T'k k` after the allocation, the exceptional set `Exk k ⊆ X` and the set `Qk k` of
cells; `F` gives the pools. Under the properties of Steps 1–3 and the numerical conditions, there
are a labelling `σ` of `X` and an injective labelling `g` of `Y` by the places such that no pair
of `H` gets labels at Hamming distance at most `1`. -/
theorem exists_free_labelling {κ : Type*} [Fintype κ] (hb : b ≤ m)
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (F : (Fin m → Bool) ≃ Fin (2 ^ m))
    (Tk T'k Exk : κ → Finset (Fin (2 ^ m))) (Qk : κ → Finset (Fin b → Bool))
    (w₀ w₁ : κ → ℕ) (r z₁ : ℕ) (μ κ₀ κ₁ η₂ η₀ φ t ε p xmax : ℝ)
    -- the parts and the cells
    (hQdisj : ∀ k k', k ≠ k' → Disjoint (Qk k) (Qk k')) (hQcover : ∀ q, ∃ k, q ∈ Qk k)
    (hQne : ∀ k, (Qk k).Nonempty)
    (hT'disj : ∀ k k', k ≠ k' → Disjoint (T'k k) (T'k k'))
    (hT'card : ∀ k, (T'k k).card = (Qk k).card * 2 ^ (m - b))
    (hloss : ∀ k, ((Tk k \ T'k k).card : ℝ) ≤ ε * (Tk k).card)
    (hgain : ∀ k, ((T'k k \ Tk k).card : ℝ) ≤ ε * (Tk k).card)
    (hTpos : ∀ k, 0 < (Tk k).card)
    -- the pools
    (hEx : ∀ k u, cellOf hb u ∈ nearCells (Qk k) → F u ∉ Exk k)
    (hP1 : ∀ y q, (colSet H y ∩ (cellSet hb q).image F).card < z₁)
    (hC4 : ∀ k, ∀ q ∈ nearCells (Qk k), ∀ C ⊆ Tk k, φ * (Tk k).card ≤ C.card →
      ((((cellSet hb q).image F).filter
        (fun x => η₂ * C.card < ((rowSet H x ∩ C).card : ℝ))).card : ℝ) < κ₀ * 2 ^ (m - b))
    (hM2 : ∀ k, ∀ x ∉ Exk k, ((rowSet H x ∩ Tk k).card : ℝ) < η₀ * (Tk k).card)
    -- the numerical conditions that do not depend on the part
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hκ₁ : 0 ≤ κ₁) (hη₂ : 0 ≤ η₂) (hη₂' : η₂ ≤ 1 / 4)
    (hη₂r : 2 * ((r : ℝ) + 1) * η₂ ≤ 1) (ht : μ * (m + 1 : ℕ) ≤ t) (hη₀ : 0 ≤ η₀)
    (hε16 : ε ≤ 1 / 16) (hεt : ε ≤ Real.exp (-t))
    (hz₁ : (z₁ : ℝ) ≤ μ * (2 ^ (m - b) - m))
    (hκ : κ₀ * 2 ^ (m - b) ≤ κ₁ * (2 ^ (m - b) - m))
    (hφ : φ ≤ Real.exp (-5.39 * t) / 2)
    (hrη : 1 / 2 + ((r : ℝ) + 1) * η₀ + ε ≤ 1) (hr4 : (r : ℝ) * (4 * η₀) ≤ 1 / 2)
    (hp0 : 0 ≤ p) (hp : killBound (m + 1) r μ κ₁ t ≤ p)
    (h8 : killBound (m + 1) 0 μ κ₁ t ≤ 1 / 8) (hx : 0 ≤ xmax)
    (hN2 : 4 * ((m : ℝ) + 1) ^ 2 * p + ((b : ℝ) + 1) ^ 2 * xmax ≤ 1 / 2)
    (hN3 : (Fintype.card κ : ℝ) * xmax ≤ 1 / 4)
    -- the numerical conditions for every part
    (hw₀a : ∀ k, Real.exp (-t) * (Tk k).card ≤ w₀ k)
    (hw₁a : ∀ k, Real.exp (-4 * t) * (Tk k).card ≤ w₁ k)
    (hw : ∀ k, 2 * (w₀ k : ℝ) ≤ (T'k k).card / 2 * (1 - μ) ^ (m + 1))
    (hw6 : ∀ k, 6 * w₀ k ≤ (T'k k).card) (hw₁3 : ∀ k, 3 * w₁ k ≤ (T'k k).card)
    (hregnum : ∀ k, (2 : ℝ) ^ m * Real.exp (-2 * (0.8 * η₀ * w₁ k) ^ 2 / w₁ k) < 1)
    (h3 : ∀ k, p * (T'k k).card ≤ (Tk k).card / 2 * Real.exp (-1.39 * t))
    (hGnum : ∀ k, Real.exp (4 * p * ((b : ℝ) + 1) ^ 2 * (region hb (Qk k)).card + 1 / 2) *
      badPartBound hb (Qk k) (T'k k).card (Tk k ∩ T'k k).card (w₀ k) (w₁ k)
        ((T'k k).card / 2 * (1 - μ) ^ (m + 1)) ((Tk k).card / 2 * Real.exp (-1.39 * t))
        (killBound (m + 1) 0 μ κ₁ t) (killBound (m + 1) r μ κ₁ t) ((1 - μ) ^ (m + 1)) ≤ xmax) :
    ∃ (σ : (Fin m → Bool) ≃ Fin (2 ^ m)) (g : (Fin m → Bool) → Fin (2 ^ m)),
      Function.Injective g ∧
      ∀ a a', (univ.filter (fun i => a i ≠ a' i)).card ≤ 1 → (σ a, g a') ∉ H := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hLnn : (0 : ℝ) ≤ (labellings hb F).card := by positivity
  have hTposR : ∀ k, (0 : ℝ) < (Tk k).card := fun k => by exact_mod_cast hTpos k
  have hTcsub : ∀ k, Tk k ∩ T'k k ⊆ Tk k := fun k => Finset.inter_subset_left
  have hTccard : ∀ k, (1 - ε) * ((Tk k).card : ℝ) ≤ ((Tk k ∩ T'k k).card : ℝ) := by
    intro k
    have h := Finset.card_sdiff_add_card_inter (Tk k) (T'k k)
    have h' : (((Tk k) \ (T'k k)).card : ℝ) + ((Tk k ∩ T'k k).card : ℝ) = (Tk k).card := by
      exact_mod_cast h
    have := hloss k
    linarith
  have hT'ge : ∀ k, (1 - ε) * ((Tk k).card : ℝ) ≤ ((T'k k).card : ℝ) := fun k =>
    (hTccard k).trans (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right)
  have hRc : ∀ k, ((region hb (Qk k)).card : ℝ) = (T'k k).card := fun k => by
    rw [card_region, hT'card]
  have hw₀pos : ∀ k, (0 : ℝ) < w₀ k := fun k =>
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hTposR k)) (hw₀a k)
  have hw₁pos : ∀ k, (0 : ℝ) < w₁ k := fun k =>
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hTposR k)) (hw₁a k)
  -- the conditions of Claim 5 for the native vertices of a part
  have hβA : ∀ k, ∀ x ∉ Exk k,
      ((rowSet H x ∩ (Tk k ∩ T'k k)).card : ℝ) ≤ η₀ * (Tk k).card := by
    intro k x hx
    refine le_trans ?_ (hM2 k x hx).le
    exact_mod_cast Finset.card_le_card
      (Finset.inter_subset_inter (Finset.Subset.refl _) (hTcsub k))
  have he139 : Real.exp (-5.39 * t) ≤ Real.exp (-1.39 * t) :=
    Real.exp_le_exp.2 (by linarith)
  have hφk : ∀ k, φ * (Tk k).card ≤ (Tk k).card / 2 * Real.exp (-1.39 * t) := by
    intro k
    have h1 := mul_le_mul_of_nonneg_right hφ (hTposR k).le
    have h2 := mul_le_mul_of_nonneg_right he139 (hTposR k).le
    linarith
  have hAk : ∀ k, ((Tk k).card : ℝ) / 2 + ((r : ℝ) + 1) * (η₀ * (Tk k).card) ≤
      ((Tk k ∩ T'k k).card : ℝ) := by
    intro k
    have h1 := mul_le_mul_of_nonneg_right hrη (hTposR k).le
    have h2 := hTccard k
    linarith
  have hAk' : ∀ k, ((Tk k).card : ℝ) / 2 + (r : ℝ) * (η₀ * (Tk k).card) ≤
      ((Tk k ∩ T'k k).card : ℝ) := by
    intro k
    have h1 := hAk k
    have h2 : 0 ≤ η₀ * ((Tk k).card : ℝ) := mul_nonneg hη₀ (hTposR k).le
    linarith
  -- (E1) for a place of the region of the part `k`, with and without a fixed label
  have hE1 : ∀ w k, cellOf hb w ∈ Qk k →
      (((labellings hb F).filter (fun σ => ((freeAt H σ w (Tk k ∩ T'k k)).card : ℝ) <
        (Tk k).card / 2 * Real.exp (-1.39 * t))).card : ℝ) ≤ p * (labellings hb F).card := by
    intro w k hk
    exact le_trans (card_labellings_few_free_le hb H F (Tk k) (Exk k) (Qk k) w hk r z₁
      (Tk k ∩ T'k k) (hTcsub k) (Tk k).card μ κ₀ κ₁ (η₀ * (Tk k).card) η₂ φ t (hTposR k) hμ
      hκ₁ (mul_nonneg hη₀ (hTposR k).le) hη₂ hη₂' hη₂r ht hz₁ hκ (hEx k) hP1 (hC4 k) (hβA k)
      (hφk k) (hAk' k)) (mul_le_mul_of_nonneg_right hp hLnn)
  have hE1c : ∀ w k, cellOf hb w ∈ Qk k → ∀ (j : Fin (m + 1)) (x : Fin (2 ^ m)),
      (((labellings hb F).filter (fun σ => σ (nbhdTuple w j) = x ∧
        ((freeAt H σ w (Tk k ∩ T'k k)).card : ℝ) <
          (Tk k).card / 2 * Real.exp (-1.39 * t))).card : ℝ) ≤
        p * ((labellings hb F).filter (fun σ => σ (nbhdTuple w j) = x)).card := by
    intro w k hk j x
    exact le_trans (card_labellings_few_free_le_of_apply_eq hb H F (Tk k) (Exk k) (Qk k) w hk
      r z₁ (Tk k ∩ T'k k) (hTcsub k) (Tk k).card μ κ₀ κ₁ (η₀ * (Tk k).card) η₂ φ t (hTposR k)
      hμ hκ₁ hη₂ hη₂' hη₂r ht hz₁ hκ (hEx k) hP1 (hC4 k) (hβA k) (hφk k) (hAk k) j x)
      (mul_le_mul_of_nonneg_right hp (by positivity))
  -- the bad event of a place
  obtain ⟨BP, hBPdef⟩ : ∃ BP : (Fin m → Bool) → ((Fin m → Bool) ≃ Fin (2 ^ m)) → Prop,
      ∀ w σ, BP w σ ↔ ∃ k, cellOf hb w ∈ Qk k ∧
        ((freeAt H σ w (Tk k ∩ T'k k)).card : ℝ) < (Tk k).card / 2 * Real.exp (-1.39 * t) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have hBPiff : ∀ w k, cellOf hb w ∈ Qk k → ∀ σ, (BP w σ ↔
      ((freeAt H σ w (Tk k ∩ T'k k)).card : ℝ) < (Tk k).card / 2 * Real.exp (-1.39 * t)) := by
    intro w k hk σ
    rw [hBPdef]
    constructor
    · rintro ⟨k', hk', h⟩
      have hkk : k' = k := by
        by_contra hne
        exact (Finset.disjoint_left.1 (hQdisj k' k hne)) hk' hk
      rw [hkk] at h
      exact h
    · intro h
      exact ⟨k, hk, h⟩
  have hBPdep : ∀ w σ σ', (∀ u ∈ nbhd w, σ u = σ' u) → (BP w σ ↔ BP w σ') := by
    intro w σ σ' h
    have hrow : (fun j => rowSet H (σ (nbhdTuple w j))) =
        fun j => rowSet H (σ' (nbhdTuple w j)) := by
      funext j
      rw [h _ (mem_nbhd.2 ⟨j, rfl⟩)]
    have hfree : ∀ A, freeAt H σ w A = freeAt H σ' w A := by
      intro A
      unfold freeAt
      rw [hrow]
    rw [hBPdef, hBPdef]
    simp only [hfree]
  have hPa : ∀ w, (((labellings hb F).filter (fun σ => BP w σ)).card : ℝ) ≤
      p * (labellings hb F).card := by
    intro w
    obtain ⟨k, hk⟩ := hQcover (cellOf hb w)
    refine le_trans ?_ (hE1 w k hk)
    exact cast_card_filter_le_of_imp _ _ _ _ (fun σ _ (h : BP w σ) => (hBPiff w k hk σ).1 h)
  have hPb : ∀ w j x, (((labellings hb F).filter
      (fun σ => σ (nbhdTuple w j) = x ∧ BP w σ)).card : ℝ) ≤
      p * ((labellings hb F).filter (fun σ => σ (nbhdTuple w j) = x)).card := by
    intro w j x
    obtain ⟨k, hk⟩ := hQcover (cellOf hb w)
    refine le_trans ?_ (hE1c w k hk j x)
    exact cast_card_filter_le_of_imp _ _ _ _
      (fun σ _ (h : σ (nbhdTuple w j) = x ∧ BP w σ) => ⟨h.1, (hBPiff w k hk σ).1 h.2⟩)
  -- the bad event of a part
  have hG : ∀ k, Real.exp (4 * p * ((b : ℝ) + 1) ^ 2 * (region hb (Qk k)).card + 1 / 2) *
      (((labellings hb F).filter (fun σ => BadPart hb H (Qk k) (T'k k) (Tk k ∩ T'k k) (Exk k)
        (w₀ k) (w₁ k) ((T'k k).card / 2 * (1 - μ) ^ (m + 1))
        ((Tk k).card / 2 * Real.exp (-1.39 * t)) (4 * η₀ * w₁ k) σ)).card : ℝ) ≤
      xmax * (labellings hb F).card := by
    intro k
    have hpow : (0 : ℝ) ≤ (1 - μ) ^ (m + 1) := pow_nonneg (by linarith) _
    have hRnn : (0 : ℝ) ≤ (T'k k).card := Nat.cast_nonneg _
    have hE2k : ∀ w ∈ region hb (Qk k), ∀ W₀ ∈ powersetCard (w₀ k) (Tk k ∩ T'k k),
        (((labellings hb F).filter (fun σ => freeAt H σ w W₀ = ∅)).card : ℝ) ≤
          killBound (m + 1) 0 μ κ₁ t * (labellings hb F).card := by
      intro w hw W₀ hW₀
      rw [Finset.mem_powersetCard] at hW₀
      refine le_trans ?_ (card_labellings_few_free_le hb H F (Tk k) (Exk k) (Qk k) w
        (mem_region.1 hw) 0 z₁ W₀ (hW₀.1.trans (hTcsub k)) (2 * (w₀ k : ℝ)) μ κ₀ κ₁ (w₀ k) η₂
        φ t (mul_pos two_pos (hw₀pos k)) hμ hκ₁ (Nat.cast_nonneg _) hη₂ hη₂'
        (by push_cast; linarith) ht hz₁ hκ (hEx k) hP1 (hC4 k) ?_ ?_ ?_)
      · refine cast_card_filter_le_of_imp _ _ _ _ (fun σ _ (h : freeAt H σ w W₀ = ∅) => ?_)
        have h0 : ((freeAt H σ w W₀).card : ℝ) = 0 := by
          rw [h, Finset.card_empty, Nat.cast_zero]
        show ((freeAt H σ w W₀).card : ℝ) < 2 * (w₀ k : ℝ) / 2 * Real.exp (-1.39 * t)
        rw [h0]
        exact mul_pos (by linarith [hw₀pos k]) (Real.exp_pos _)
      · intro x _
        rw [← hW₀.2]
        exact_mod_cast Finset.card_le_card Finset.inter_subset_right
      · have hsplit : Real.exp (-2.39 * t) * ((Tk k).card : ℝ) =
            Real.exp (-t) * (Tk k).card * Real.exp (-1.39 * t) := by
          have h : Real.exp (-2.39 * t) = Real.exp (-t) * Real.exp (-1.39 * t) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [h]
          ring
        have he2 : Real.exp (-5.39 * t) ≤ Real.exp (-2.39 * t) :=
          Real.exp_le_exp.2 (by linarith)
        have h1 := mul_le_mul_of_nonneg_right hφ (hTposR k).le
        have h2 := mul_le_mul_of_nonneg_right he2 (hTposR k).le
        have h4 := mul_le_mul_of_nonneg_right (hw₀a k) (Real.exp_pos (-1.39 * t)).le
        have h5 : 0 ≤ Real.exp (-5.39 * t) * ((Tk k).card : ℝ) :=
          mul_nonneg (Real.exp_pos _).le (hTposR k).le
        linarith
      · rw [hW₀.2]
        push_cast
        linarith
    have hE3k : ∀ w ∈ region hb (Qk k), ∀ W₀ ∈ powersetCard (w₁ k) (Tk k ∩ T'k k),
        (∀ x ∉ Exk k, ((rowSet H x ∩ W₀).card : ℝ) ≤ 4 * η₀ * w₁ k) →
        (((labellings hb F).filter (fun σ => freeAt H σ w W₀ = ∅)).card : ℝ) ≤
          killBound (m + 1) r μ κ₁ t * (labellings hb F).card := by
      intro w hw W₀ hW₀ hreg
      rw [Finset.mem_powersetCard] at hW₀
      refine le_trans ?_ (card_labellings_few_free_le hb H F (Tk k) (Exk k) (Qk k) w
        (mem_region.1 hw) r z₁ W₀ (hW₀.1.trans (hTcsub k)) (w₁ k : ℝ) μ κ₀ κ₁
        (4 * η₀ * w₁ k) η₂ φ t (hw₁pos k) hμ hκ₁
        (mul_nonneg (mul_nonneg (by norm_num) hη₀) (Nat.cast_nonneg _)) hη₂ hη₂' hη₂r ht hz₁
        hκ (hEx k) hP1 (hC4 k) hreg ?_ ?_)
      · refine cast_card_filter_le_of_imp _ _ _ _ (fun σ _ (h : freeAt H σ w W₀ = ∅) => ?_)
        have h0 : ((freeAt H σ w W₀).card : ℝ) = 0 := by
          rw [h, Finset.card_empty, Nat.cast_zero]
        show ((freeAt H σ w W₀).card : ℝ) < (w₁ k : ℝ) / 2 * Real.exp (-1.39 * t)
        rw [h0]
        exact mul_pos (by linarith [hw₁pos k]) (Real.exp_pos _)
      · have hsplit : Real.exp (-5.39 * t) * ((Tk k).card : ℝ) =
            Real.exp (-4 * t) * (Tk k).card * Real.exp (-1.39 * t) := by
          have h : Real.exp (-5.39 * t) = Real.exp (-4 * t) * Real.exp (-1.39 * t) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [h]
          ring
        have h1 := mul_le_mul_of_nonneg_right hφ (hTposR k).le
        have h4 := mul_le_mul_of_nonneg_right (hw₁a k) (Real.exp_pos (-1.39 * t)).le
        linarith
      · rw [hW₀.2]
        have h1 := mul_le_mul_of_nonneg_right hr4 (Nat.cast_nonneg (w₁ k) : (0 : ℝ) ≤ w₁ k)
        linarith
    have hd : ((T'k k).card : ℝ) / 2 * (1 - μ) ^ (m + 1) ≤
        (1 - μ) ^ (m + 1) * (region hb (Qk k)).card := by
      rw [hRc k]
      have h1 : 0 ≤ (1 - μ) ^ (m + 1) * ((T'k k).card : ℝ) := mul_nonneg hpow hRnn
      linarith
    have h2 : killBound (m + 1) 0 μ κ₁ t * (region hb (Qk k)).card ≤
        ((region hb (Qk k)).card : ℝ) / 4 := by
      rw [hRc k]
      have h1 := mul_le_mul_of_nonneg_right h8 hRnn
      linarith
    have h3' : killBound (m + 1) r μ κ₁ t * (region hb (Qk k)).card ≤
        ((Tk k).card : ℝ) / 2 * Real.exp (-1.39 * t) := by
      rw [hRc k]
      exact (mul_le_mul_of_nonneg_right hp hRnn).trans (h3 k)
    have hbad : (((labellings hb F).filter (fun σ => BadPart hb H (Qk k) (T'k k)
        (Tk k ∩ T'k k) (Exk k) (w₀ k) (w₁ k) ((T'k k).card / 2 * (1 - μ) ^ (m + 1))
        ((Tk k).card / 2 * Real.exp (-1.39 * t)) (4 * η₀ * w₁ k) σ)).card : ℝ) ≤
        badPartBound hb (Qk k) (T'k k).card (Tk k ∩ T'k k).card (w₀ k) (w₁ k)
          ((T'k k).card / 2 * (1 - μ) ^ (m + 1)) ((Tk k).card / 2 * Real.exp (-1.39 * t))
          (killBound (m + 1) 0 μ κ₁ t) (killBound (m + 1) r μ κ₁ t) ((1 - μ) ^ (m + 1)) *
          (labellings hb F).card :=
      card_labellings_badPart_le hb H F (Qk k) (hQne k) (T'k k) (Tk k ∩ T'k k) (Exk k)
        (w₀ k) (w₁ k) ((T'k k).card / 2 * (1 - μ) ^ (m + 1))
        ((Tk k).card / 2 * Real.exp (-1.39 * t)) (4 * η₀ * w₁ k)
        (killBound (m + 1) 0 μ κ₁ t) (killBound (m + 1) r μ κ₁ t) ((1 - μ) ^ (m + 1))
        (fun w _ y _ => card_labellings_forall_notMem_ge hb H F w y z₁ μ hμ.le hμ1 hz₁ hP1)
        hE2k hE3k hd h2 h3'
    have h4 := mul_le_mul_of_nonneg_left hbad
      (Real.exp_pos (4 * p * ((b : ℝ) + 1) ^ 2 * (region hb (Qk k)).card + 1 / 2)).le
    have h5 := mul_le_mul_of_nonneg_right (hGnum k) hLnn
    linarith
  -- Step 6: a labelling of `X` without bad events
  obtain ⟨σ, -, hnoP, hnoG⟩ := exists_labelling_avoiding hb F Qk hQdisj BP
    (fun k σ => BadPart hb H (Qk k) (T'k k) (Tk k ∩ T'k k) (Exk k) (w₀ k) (w₁ k)
      ((T'k k).card / 2 * (1 - μ) ^ (m + 1)) ((Tk k).card / 2 * Real.exp (-1.39 * t))
      (4 * η₀ * w₁ k) σ)
    hBPdep (fun k σ σ' h => badPart_congr hb H (Qk k) _ _ _ _ _ _ _ _ σ σ' h) p xmax hp0 hx
    hPa hPb hG hN2 hN3
  -- Step 7: the labelling of `Y`
  have hforeign : ∀ k, (T'k k \ (Tk k ∩ T'k k)).card ≤ w₀ k := by
    intro k
    have hsub : T'k k \ (Tk k ∩ T'k k) ⊆ T'k k \ Tk k := by
      intro y hy
      rw [Finset.mem_sdiff] at hy ⊢
      exact ⟨hy.1, fun hyT => hy.2 (Finset.mem_inter.2 ⟨hyT, hy.1⟩)⟩
    have h1 : ((T'k k \ (Tk k ∩ T'k k)).card : ℝ) ≤ ((T'k k \ Tk k).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have h2 := hgain k
    have h3 := mul_le_mul_of_nonneg_right hεt (hTposR k).le
    have h4 := hw₀a k
    have h5 : ((T'k k \ (Tk k ∩ T'k k)).card : ℝ) ≤ (w₀ k : ℝ) := by linarith
    exact_mod_cast h5
  have hreg : ∀ k, ∀ W, W ⊆ Tk k ∩ T'k k → (T'k k).card ≤ 3 * W.card →
      ∃ W₀, W₀ ⊆ W ∧ W₀.card = w₁ k ∧
        ∀ x ∉ Exk k, ((rowSet H x ∩ W₀).card : ℝ) ≤ 4 * η₀ * w₁ k := by
    intro k W hW hWcard
    have hw₁posN : 0 < w₁ k := by exact_mod_cast hw₁pos k
    have hw₁W : w₁ k ≤ W.card := by
      have := hw₁3 k
      omega
    have hNW : ((Tk k).card : ℝ) ≤ 3.2 * W.card := by
      have h1 := hT'ge k
      have h2 : ((T'k k).card : ℝ) ≤ 3 * W.card := by exact_mod_cast hWcard
      have h3 := mul_le_mul_of_nonneg_right hε16 (hTposR k).le
      linarith
    have hAx : ∀ x : {x // x ∉ Exk k}, ((rowSet H x.1 ∩ W).card : ℝ) ≤
        3.2 * η₀ * W.card := by
      intro x
      have h1 : ((rowSet H x.1 ∩ W).card : ℝ) ≤ ((rowSet H x.1 ∩ Tk k).card : ℝ) := by
        exact_mod_cast Finset.card_le_card
          (Finset.inter_subset_inter (Finset.Subset.refl _) (hW.trans (hTcsub k)))
      have h2 := hM2 k x.1 x.2
      have h3 := mul_le_mul_of_nonneg_left hNW hη₀
      linarith
    have hsum : (Fintype.card {x // x ∉ Exk k} : ℝ) *
        Real.exp (-2 * (0.8 * η₀ * w₁ k) ^ 2 / w₁ k) < 1 := by
      have h1 : (Fintype.card {x // x ∉ Exk k} : ℝ) ≤ 2 ^ m := by
        have h := Fintype.card_subtype_le (fun x : Fin (2 ^ m) => x ∉ Exk k)
        rw [Fintype.card_fin] at h
        exact_mod_cast h
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) (hregnum k)
    obtain ⟨W₀, hW₀W, hW₀c, hW₀⟩ := exists_subset_card_inter_lt (X := {x // x ∉ Exk k}) W
      (w₁ k) hw₁W hw₁posN (fun x => rowSet H x.1) (3.2 * η₀) (0.8 * η₀ * w₁ k)
      (mul_nonneg (mul_nonneg (by norm_num) hη₀) (Nat.cast_nonneg _)) hAx hsum
    refine ⟨W₀, hW₀W, hW₀c, fun x hx => ?_⟩
    have h := hW₀ ⟨x, hx⟩
    linarith
  obtain ⟨g, hginj, hg⟩ := exists_injective_free hb H Qk hQdisj hQcover T'k
    (fun k => Tk k ∩ T'k k) Exk hT'disj (fun k => Finset.inter_subset_right) hT'card w₀ w₁
    (fun k => (T'k k).card / 2 * (1 - μ) ^ (m + 1))
    (fun k => (Tk k).card / 2 * Real.exp (-1.39 * t)) (fun k => 4 * η₀ * w₁ k) hforeign hw hw6
    hreg σ (fun w k hk => not_lt.1 fun h => hnoP w ((hBPiff w k hk σ).2 h)) hnoG
  exact ⟨σ, g, hginj, fun a a' h => notMem_of_mem_freeAt H σ a a' (g a') (hg a') h⟩

end Combine

end Erdos1035Attempt

#print axioms Erdos1035Attempt.exists_free_labelling
