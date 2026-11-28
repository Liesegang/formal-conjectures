import E1035.Numerics

/-!
# Theorem R: the numerical conditions for one part

This is a part of the assembly of Theorem R (`POLYNOMIAL_BOUND.md`). It is not checked on its
own: it imports files of this folder that are compiled separately. See `README.md`.

The theorem `hpart_of` proves the field `hpart` of `NumCond` for `p = exp (-3 t)` and
`xmax = exp (-2 n)` from a few inequalities between `m`, `b`, `t`, `μ`, `ε`, `η₀` and the lower
bound `N₀` for the size of a part.
-/

namespace Erdos1035Attempt

open Finset

section PartConditionsAll

/-- **The numerical conditions for one part.** -/
theorem hpart_of (m b : ℕ) (μ t ε η₀ N₀ : ℝ) (hb1 : (b : ℝ) + 1 ≤ (m : ℝ) + 1) (ht : 100 ≤ t)
    (hε : ε ≤ 1 / 16) (hμ0 : 0 ≤ μ) (hμ12 : μ ≤ 1 / 2)
    (hμt : 2 * μ * ((m : ℝ) + 1) ≤ t / 2)
    (hN₀ : 64 * Real.exp (6 * t) * ((m : ℝ) + 1) ^ 4 ≤ N₀)
    (hQ4 : (m : ℝ) + 1 ≤ 1.28 * η₀ ^ 2 * (Real.exp (-4 * t) * N₀))
    (h9 : 2048 * ((m : ℝ) + 1) ^ 5 ≤ Real.exp (0.2 * t)) :
    ∀ N N' : ℕ, N₀ < N → (N : ℝ) ≤ 2 ^ m → (1 - ε) * (N : ℝ) ≤ N' → (N' : ℝ) ≤ (1 + ε) * N →
      2 * (⌈Real.exp (-t) * N⌉₊ : ℝ) ≤ (N' : ℝ) / 2 * (1 - μ) ^ (m + 1) ∧
      6 * ⌈Real.exp (-t) * N⌉₊ ≤ N' ∧
      3 * ⌈Real.exp (-4 * t) * N⌉₊ ≤ N' ∧
      (2 : ℝ) ^ m * Real.exp (-2 * (0.8 * η₀ * (⌈Real.exp (-4 * t) * N⌉₊ : ℝ)) ^ 2 /
        (⌈Real.exp (-4 * t) * N⌉₊ : ℝ)) < 1 ∧
      Real.exp (-3 * t) * N' ≤ (N : ℝ) / 4 * Real.exp (-1.39 * t) ∧
      Real.exp (4 * Real.exp (-3 * t) * ((b : ℝ) + 1) ^ 2 * N' + 1 / 2) *
        partBound m b N N' ⌈Real.exp (-t) * N⌉₊ ⌈Real.exp (-4 * t) * N⌉₊ μ t ≤
        Real.exp (-2 * ((m : ℝ) + 1)) := by
  intro N N' hN hN2m hlow hhigh
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hN₀pos : 0 < N₀ := lt_of_lt_of_le (by positivity) hN₀
  have hNR : (0 : ℝ) < N := lt_trans hN₀pos hN
  have hNpos : 0 < N := by exact_mod_cast hNR
  have hNbig : 64 * Real.exp (6 * t) * ((m : ℝ) + 1) ^ 4 ≤ N := hN₀.trans hN.le
  have hN64 : (64 : ℝ) * Real.exp (6 * t) ≤ N := by
    refine le_trans ?_ hNbig
    have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
    exact le_mul_of_one_le_right (by positivity) h1
  have h64 : (64 : ℝ) ≤ N := by
    have h1 := Real.one_le_exp (by positivity : (0 : ℝ) ≤ 6 * t)
    linarith
  have hεN : ε * N ≤ 1 / 16 * N := mul_le_mul_of_nonneg_right hε hNR.le
  have hN'lo : 15 / 16 * (N : ℝ) ≤ N' := by linarith
  have hN'hi : (N' : ℝ) ≤ 17 / 16 * N := by linarith
  have he1 : Real.exp (-t) ≤ 1 / 101 := by
    refine (exp_neg_le_inv_one_add ht0).trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have he1pos : 0 < Real.exp (-t) := Real.exp_pos _
  have he4 : Real.exp (-4 * t) ≤ Real.exp (-t) := Real.exp_le_exp.2 (by linarith)
  have he4pos : 0 < Real.exp (-4 * t) := Real.exp_pos _
  have hw₀ := (Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.exp (-t) * (N : ℝ))).le
  have hw₁ := (Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.exp (-4 * t) * (N : ℝ))).le
  have hw₁' : Real.exp (-4 * t) * N ≤ (⌈Real.exp (-4 * t) * (N : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hε₄ : Real.exp (-t / 2) ≤ (1 - μ) ^ (m + 1) := by
    have h1 := exp_neg_two_mul_le_one_sub hμ0 hμ12
    have h2 : Real.exp (-2 * μ) ^ (m + 1) ≤ (1 - μ) ^ (m + 1) :=
      pow_le_pow_left₀ (Real.exp_pos _).le h1 _
    refine le_trans ?_ h2
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h, hh⟩ : ∃ h : ℝ, h = Real.exp (-t / 2) := ⟨_, rfl⟩
    have hhpos : 0 < h := by
      rw [hh]
      exact Real.exp_pos _
    have hh1 : h ≤ 1 / 51 := by
      have e : -t / 2 = -(t / 2) := by ring
      rw [hh, e]
      refine (exp_neg_le_inv_one_add (by linarith)).trans ?_
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hhh : Real.exp (-t) = h * h := by
      rw [hh, ← Real.exp_add]
      congr 1
      ring
    have hNh : 64 ≤ (N : ℝ) * h := by
      have h1 : 1 ≤ Real.exp (6 * t) * h := by
        rw [hh, ← Real.exp_add]
        have := Real.add_one_le_exp (6 * t + -t / 2)
        linarith
      have h2 := mul_le_mul_of_nonneg_right hN64 hhpos.le
      nlinarith
    rw [← hh] at hε₄
    have h3 : 15 / 16 * (N : ℝ) / 2 * h ≤ (N' : ℝ) / 2 * (1 - μ) ^ (m + 1) :=
      mul_le_mul (by linarith) hε₄ hhpos.le (by positivity)
    have h4 : h * ((N : ℝ) * h) ≤ 1 / 51 * ((N : ℝ) * h) :=
      mul_le_mul_of_nonneg_right hh1 (by positivity)
    rw [hhh] at hw₀ ⊢
    nlinarith
  · have h1 : (6 : ℝ) * (⌈Real.exp (-t) * (N : ℝ)⌉₊ : ℝ) ≤ N' := by
      have h2 := mul_le_mul_of_nonneg_right he1 hNR.le
      linarith
    exact_mod_cast h1
  · have h1 : (3 : ℝ) * (⌈Real.exp (-4 * t) * (N : ℝ)⌉₊ : ℝ) ≤ N' := by
      have h2 := mul_le_mul_of_nonneg_right (he4.trans he1) hNR.le
      linarith
    exact_mod_cast h1
  · obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (⌈Real.exp (-4 * t) * (N : ℝ)⌉₊ : ℝ) := ⟨_, rfl⟩
    rw [← hw] at hw₁' ⊢
    have hwpos : 0 < w := lt_of_lt_of_le (by positivity) hw₁'
    have hwne : w ≠ 0 := hwpos.ne'
    have hexp : -2 * (0.8 * η₀ * w) ^ 2 / w = -(1.28 * η₀ ^ 2 * w) := by
      field_simp
      ring
    rw [hexp]
    have h1 : (m : ℝ) + 1 ≤ 1.28 * η₀ ^ 2 * w := by
      refine hQ4.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact (mul_le_mul_of_nonneg_left hN.le he4pos.le).trans hw₁'
    calc (2 : ℝ) ^ m * Real.exp (-(1.28 * η₀ ^ 2 * w))
        ≤ Real.exp m * Real.exp (-((m : ℝ) + 1)) :=
          mul_le_mul (two_pow_le_exp m) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
            (Real.exp_pos _).le
      _ = Real.exp (-1) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ < 1 := by
          have h2 : Real.exp (-1) < Real.exp 0 := Real.exp_lt_exp.2 (by norm_num)
          rwa [Real.exp_zero] at h2
  · have hsplit : Real.exp (-3 * t) = Real.exp (-1.61 * t) * Real.exp (-1.39 * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hf : Real.exp (-1.61 * t) ≤ 1 / 162 := by
      have e : -1.61 * t = -(1.61 * t) := by ring
      rw [e]
      refine (exp_neg_le_inv_one_add (by positivity)).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h1 : Real.exp (-1.61 * t) * N' ≤ (N : ℝ) / 4 := by
      have h2 := mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg N' : (0 : ℝ) ≤ N')
      linarith
    rw [hsplit]
    have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-1.39 * t)).le
    nlinarith
  · exact partBound_le m b N N' _ _ μ t hb1 ht hNpos hN2m hN'lo hN'hi hw₀ hw₁ hε₄ h9 hNbig

end PartConditionsAll

end Erdos1035Attempt

#print axioms Erdos1035Attempt.hpart_of
