import E1035.Assembly

/-!
# Theorem R: the numerical conditions

This is a part of the assembly of Theorem R (`POLYNOMIAL_BOUND.md`). It is not checked on its
own: it imports files of this folder that are compiled separately. See `README.md`.

The parameters are chosen in terms of `n = m + 1` and `x = n ^ (1 / 10)`; see `NOTES.md`,
追記35. This file derives the numerical conditions `NumCond` from a short list of inequalities
between `x`, `n`, `t = 18 e ^ 16 x`, `r`, `b` and `b₂` (the structure `Master`).
-/

namespace Erdos1035Attempt

open Finset

section NumericalHelpers

theorem exp_neg_le_inv_one_add {y : ℝ} (hy : 0 ≤ y) : Real.exp (-y) ≤ 1 / (1 + y) := by
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (by linarith) ?_
  have := Real.add_one_le_exp y
  linarith

theorem two_pow_le_exp (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp k := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  calc (2 : ℝ) ^ k ≤ Real.exp 1 ^ k := pow_le_pow_left₀ (by norm_num) h2 k
    _ = Real.exp k := by rw [← Real.exp_nat_mul, mul_one]

/-- A binomial coefficient of a number that is at most `2 ^ m`. -/
theorem choose_le_exp (N w m : ℕ) (h : (N : ℝ) ≤ 2 ^ m) :
    ((N.choose w : ℕ) : ℝ) ≤ Real.exp ((m : ℝ) * w) := by
  have h1 : ((N.choose w : ℕ) : ℝ) ≤ (N : ℝ) ^ w := by
    exact_mod_cast Nat.choose_le_pow N w
  have h2 : (N : ℝ) ≤ Real.exp m := h.trans (two_pow_le_exp m)
  calc ((N.choose w : ℕ) : ℝ) ≤ (N : ℝ) ^ w := h1
    _ ≤ Real.exp m ^ w := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 w
    _ = Real.exp ((m : ℝ) * w) := by rw [← Real.exp_nat_mul, mul_comm]

/-- The product of `exp Θ` and three terms that are at most `exp (c - 2 E)`. -/
theorem exp_mul_three_le (c E Θ T₁ T₂ T₃ : ℝ) (hT : 0 ≤ T₁ + T₂ + T₃)
    (h1 : T₁ ≤ Real.exp (c - 2 * E)) (h2 : T₂ ≤ Real.exp (c - 2 * E))
    (h3 : T₃ ≤ Real.exp (c - 2 * E)) (hΘ : Θ ≤ E + 1 / 2) (hE : 3 * c + 3 ≤ E) :
    Real.exp Θ * (T₁ + T₂ + T₃) ≤ Real.exp (-2 * c) := by
  have h3e : (3 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (2 : ℝ)
    linarith
  have hpos : (0 : ℝ) < Real.exp (c - 2 * E) := Real.exp_pos _
  calc Real.exp Θ * (T₁ + T₂ + T₃)
      ≤ Real.exp (E + 1 / 2) * (Real.exp 2 * Real.exp (c - 2 * E)) := by
        refine mul_le_mul (Real.exp_le_exp.2 hΘ) ?_ hT (Real.exp_pos _).le
        nlinarith
    _ = Real.exp (E + 1 / 2 + (2 + (c - 2 * E))) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (-2 * c) := Real.exp_le_exp.2 (by linarith)

/-- The condition `hsum` of the pools. -/
theorem hsum_of (m b a₀ z₁ z₂ : ℕ) (h1 : 2 * (m + b + 2) ≤ z₁)
    (h2 : 2 * (m + b + m * a₀ + 2) ≤ z₂) :
    (2 : ℝ) ^ m * 2 ^ b * (1 / 2) ^ (z₁ / 2) +
      2 ^ m * 2 ^ b * (2 ^ m) ^ a₀ * (1 / 2) ^ (z₂ / 2) < 1 := by
  have hk1 : m + b + 2 ≤ z₁ / 2 := by omega
  have hk2 : m + b + m * a₀ + 2 ≤ z₂ / 2 := by omega
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have e1 : (1 / 2 : ℝ) ^ (z₁ / 2) ≤ (1 / 2) ^ (m + b + 2) :=
    pow_le_pow_of_le_one hhalf hhalf1 hk1
  have e2 : (1 / 2 : ℝ) ^ (z₂ / 2) ≤ (1 / 2) ^ (m + b + m * a₀ + 2) :=
    pow_le_pow_of_le_one hhalf hhalf1 hk2
  have f1 : (2 : ℝ) ^ m * 2 ^ b * (1 / 2) ^ (m + b + 2) = 1 / 4 := by
    rw [one_div, inv_pow, pow_add, pow_add]
    field_simp
    norm_num
  have f2 : (2 : ℝ) ^ m * 2 ^ b * (2 ^ m) ^ a₀ * (1 / 2) ^ (m + b + m * a₀ + 2) = 1 / 4 := by
    rw [one_div, inv_pow, ← pow_mul, pow_add, pow_add, pow_add]
    field_simp
    norm_num
  have g1 : (2 : ℝ) ^ m * 2 ^ b * (1 / 2) ^ (z₁ / 2) ≤ 1 / 4 := by
    rw [← f1]
    exact mul_le_mul_of_nonneg_left e1 (by positivity)
  have g2 : (2 : ℝ) ^ m * 2 ^ b * (2 ^ m) ^ a₀ * (1 / 2) ^ (z₂ / 2) ≤ 1 / 4 := by
    rw [← f2]
    exact mul_le_mul_of_nonneg_left e2 (by positivity)
  linarith

/-- The condition `hsample` of the pools. -/
theorem hsample_of (m a₀ : ℕ) (η₂ : ℝ) (hη : 0 < η₂) (ha : 17 * ((m : ℝ) + 1) / η₂ ≤ a₀) :
    (2 : ℝ) ^ m * Real.exp (-(η₂ * a₀) / 24) < 1 := by
  have h1 : 17 * ((m : ℝ) + 1) ≤ η₂ * a₀ := by
    rw [div_le_iff₀ hη] at ha
    linarith
  have h2 : (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h2, ← Real.exp_add, ← Real.exp_zero]
  refine Real.exp_lt_exp.2 ?_
  have h3 := Real.log_two_lt_d9
  have h4 : (m : ℝ) * Real.log 2 ≤ (m : ℝ) * 0.6931471808 :=
    mul_le_mul_of_nonneg_left h3.le (Nat.cast_nonneg m)
  have h5 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

end NumericalHelpers

section PartConditions

set_option maxHeartbeats 1600000 in
-- The proof is one long chain of estimates with many hypotheses in the context.
/-- **The bad event of a part has weight at most `exp (-2 n)`** (the last condition of the field
`hpart` of `NumCond`), for `p = exp (-3 t)`. -/
theorem partBound_le (m b N N' w₀ w₁ : ℕ) (μ t : ℝ) (hb1 : (b : ℝ) + 1 ≤ (m : ℝ) + 1)
    (ht : 100 ≤ t) (hNpos : 0 < N) (hN2m : (N : ℝ) ≤ 2 ^ m)
    (hN'lo : 15 / 16 * (N : ℝ) ≤ N') (hN'hi : (N' : ℝ) ≤ 17 / 16 * N)
    (hw₀ : (w₀ : ℝ) ≤ Real.exp (-t) * N + 1) (hw₁ : (w₁ : ℝ) ≤ Real.exp (-4 * t) * N + 1)
    (hε₄ : Real.exp (-t / 2) ≤ (1 - μ) ^ (m + 1))
    (h9 : 2048 * ((m : ℝ) + 1) ^ 5 ≤ Real.exp (0.2 * t))
    (hNbig : 64 * Real.exp (6 * t) * ((m : ℝ) + 1) ^ 4 ≤ N) :
    Real.exp (4 * Real.exp (-3 * t) * ((b : ℝ) + 1) ^ 2 * N' + 1 / 2) *
      partBound m b N N' w₀ w₁ μ t ≤ Real.exp (-2 * ((m : ℝ) + 1)) := by
  unfold partBound
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (m : ℝ) + 1 := ⟨_, rfl⟩
  rw [← hn] at hb1 h9 hNbig ⊢
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn1 : 1 ≤ n := by linarith
  have hmn : (m : ℝ) ≤ n := by linarith
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hN'R : (0 : ℝ) < N' := by linarith
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hw₀0 : (0 : ℝ) ≤ w₀ := Nat.cast_nonneg _
  have hw₁0 : (0 : ℝ) ≤ w₁ := Nat.cast_nonneg _
  -- the quantity `A`
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 8 * ((b : ℝ) + 1) * n ^ 2 := ⟨_, rfl⟩
  have hApos : 0 < A := by
    rw [hA]
    positivity
  have hAle : A ≤ 8 * n ^ 3 := by
    rw [hA]
    have h1 : ((b : ℝ) + 1) * n ^ 2 ≤ n * n ^ 2 := mul_le_mul_of_nonneg_right hb1 (by positivity)
    nlinarith
  have hnA : n * A ≤ 8 * n ^ 4 := by
    have h1 := mul_le_mul_of_nonneg_left hAle (by linarith : (0 : ℝ) ≤ n)
    nlinarith
  -- the exponentials
  obtain ⟨e1, he1⟩ : ∃ e : ℝ, e = Real.exp (-t) := ⟨_, rfl⟩
  obtain ⟨e4, he4⟩ : ∃ e : ℝ, e = Real.exp (-4 * t) := ⟨_, rfl⟩
  obtain ⟨e3, he3⟩ : ∃ e : ℝ, e = Real.exp (-3 * t) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ e : ℝ, e = Real.exp (-1.39 * t) := ⟨_, rfl⟩
  obtain ⟨e278, he278⟩ : ∃ e : ℝ, e = Real.exp (-2.78 * t) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ e : ℝ, e = Real.exp (-0.2 * t) := ⟨_, rfl⟩
  rw [← he1] at hw₀
  rw [← he4] at hw₁
  rw [← he3, ← hg]
  have he1pos : 0 < e1 := by rw [he1]; exact Real.exp_pos _
  have he4pos : 0 < e4 := by rw [he4]; exact Real.exp_pos _
  have he3pos : 0 < e3 := by rw [he3]; exact Real.exp_pos _
  have hgpos : 0 < g := by rw [hg]; exact Real.exp_pos _
  have he278pos : 0 < e278 := by rw [he278]; exact Real.exp_pos _
  have hdpos : 0 < d := by rw [hd]; exact Real.exp_pos _
  have hdn : d * (2048 * n ^ 5) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left h9 hdpos.le
    have h2 : d * Real.exp (0.2 * t) = 1 := by
      rw [hd, ← Real.exp_add]
      have : -0.2 * t + 0.2 * t = 0 := by ring
      rw [this, Real.exp_zero]
    linarith
  have hn5 : (0 : ℝ) ≤ 2048 * n ^ 5 := by positivity
  have he1d : e1 ≤ d := by
    rw [he1, hd]
    exact Real.exp_le_exp.2 (by linarith)
  have p1 : e1 * (2048 * n ^ 5) ≤ 1 := (mul_le_mul_of_nonneg_right he1d hn5).trans hdn
  have he3le : e3 ≤ e278 * d := by
    have h1 : e3 = e278 * Real.exp (-0.22 * t) := by
      rw [he3, he278, ← Real.exp_add]
      congr 1
      ring
    rw [h1, hd]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) he278pos.le
  have p3 : e3 * (2048 * n ^ 5) ≤ e278 := by
    have h1 := mul_le_mul_of_nonneg_right he3le hn5
    have h2 := mul_le_mul_of_nonneg_left hdn he278pos.le
    nlinarith
  have he4le : e4 ≤ e278 * d := by
    have h1 : e4 = e278 * Real.exp (-1.22 * t) := by
      rw [he4, he278, ← Real.exp_add]
      congr 1
      ring
    rw [h1, hd]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) he278pos.le
  have p4 : e4 * (2048 * n ^ 5) ≤ e278 := by
    have h1 := mul_le_mul_of_nonneg_right he4le hn5
    have h2 := mul_le_mul_of_nonneg_left hdn he278pos.le
    nlinarith
  have hgg : g * g = e278 := by
    rw [hg, he278, ← Real.exp_add]
    congr 1
    ring
  have he278half : e278 ≤ 1 / 2 := by
    have h1 : -2.78 * t = -(2.78 * t) := by ring
    rw [he278, h1]
    refine (exp_neg_le_inv_one_add (by positivity)).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have he278e1 : e278 ≤ e1 := by
    rw [he278, he1]
    exact Real.exp_le_exp.2 (by linarith)
  have he6 : 24 ≤ e278 * Real.exp (6 * t) := by
    have h1 : e278 * Real.exp (6 * t) = Real.exp (3.22 * t) := by
      rw [he278, ← Real.exp_add]
      congr 1
      ring
    rw [h1]
    have h2 := Real.add_one_le_exp (3.22 * t)
    linarith
  have hn4 : n ^ 4 ≤ n ^ 5 := pow_le_pow_right₀ hn1 (by norm_num)
  have hn4pos : (0 : ℝ) < n ^ 4 := by positivity
  -- `E` is the rate
  have h2E : 2 * (e278 * N / (32 * A)) = e278 * N / 16 / A := by
    field_simp
    ring
  refine exp_mul_three_le n (e278 * N / (32 * A)) _ _ _ _ (by positivity) ?_ ?_ ?_ ?_ ?_
  · -- the first term
    have hN'exp : (N' : ℝ) ≤ Real.exp n := by
      have h1 : (N' : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
        rw [pow_succ]
        linarith
      have h2 := two_pow_le_exp (m + 1)
      push_cast at h2
      rw [hn]
      exact h1.trans h2
    have hh2 : e1 ≤ ((1 - μ) ^ (m + 1)) ^ 2 := by
      have h1 : e1 = Real.exp (-t / 2) ^ 2 := by
        rw [he1, sq, ← Real.exp_add]
        congr 1
        ring
      rw [h1]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hε₄ 2
    have hnum : e278 * N / 16 ≤ ((1 - μ) ^ (m + 1)) ^ 2 * N' := by
      have a1 : e278 * N ≤ e1 * N := mul_le_mul_of_nonneg_right he278e1 hNR.le
      have a2 : 0 ≤ e1 * (N : ℝ) := by positivity
      have a3 : e1 * (15 / 16 * (N : ℝ)) ≤ ((1 - μ) ^ (m + 1)) ^ 2 * N' :=
        mul_le_mul hh2 hN'lo (by positivity) (by positivity)
      linarith
    have hX1 : -(((1 - μ) ^ (m + 1)) ^ 2 * N') / (8 * ((b : ℝ) + 1) * n ^ 2) ≤
        -(2 * (e278 * N / (32 * A))) := by
      rw [← hA, h2E, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right hnum hApos.le
    calc (N' : ℝ) * Real.exp (-(((1 - μ) ^ (m + 1)) ^ 2 * N') / (8 * ((b : ℝ) + 1) * n ^ 2))
        ≤ Real.exp n * Real.exp (-(2 * (e278 * N / (32 * A)))) :=
          mul_le_mul hN'exp (Real.exp_le_exp.2 hX1) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (n - 2 * (e278 * N / (32 * A))) := by
          rw [← Real.exp_add, sub_eq_add_neg]
  · -- the second term
    have h128 : 128 * ((b : ℝ) + 1) * n ^ 2 = 16 * A := by
      rw [hA]
      ring
    rw [h128]
    have hc1 : (m : ℝ) * w₀ - n ≤ n * (e1 * N) := by
      have h1 : (m : ℝ) * w₀ ≤ n * (e1 * N + 1) := mul_le_mul hmn hw₀ hw₀0 (by linarith)
      linarith
    have hc2 : e1 * (8 * n ^ 4) ≤ 1 / 64 := by
      have h1 : e1 * (8 * n ^ 4) * 64 ≤ e1 * (2048 * n ^ 5) := by
        have h2 := mul_le_mul_of_nonneg_left hn4 he1pos.le
        nlinarith
      linarith
    have hc3 : n * (e1 * N) * A ≤ 1 / 64 * N := by
      have h1 : e1 * (n * A) ≤ e1 * (8 * n ^ 4) := mul_le_mul_of_nonneg_left hnA he1pos.le
      have h2 := mul_le_mul_of_nonneg_right (h1.trans hc2) hNR.le
      nlinarith
    have hk : ((m : ℝ) * w₀ - n) * A ≤ (N' : ℝ) / 16 - e278 * N / 16 := by
      have h1 := mul_le_mul_of_nonneg_right hc1 hApos.le
      have h2 := mul_le_mul_of_nonneg_right he278half hNR.le
      linarith
    have hk' : (m : ℝ) * w₀ - n ≤ ((N' : ℝ) / 16 - e278 * N / 16) / A := by
      rw [le_div_iff₀ hApos]
      exact hk
    have hsplit : ((N' : ℝ) / 16 - e278 * N / 16) / A =
        (N' : ℝ) / (16 * A) - 2 * (e278 * N / (32 * A)) := by
      field_simp
      ring
    have hX2 : (m : ℝ) * w₀ + -(N' : ℝ) / (16 * A) ≤ n - 2 * (e278 * N / (32 * A)) := by
      rw [neg_div]
      linarith
    calc ((N.choose w₀ : ℕ) : ℝ) * Real.exp (-(N' : ℝ) / (16 * A))
        ≤ Real.exp ((m : ℝ) * w₀) * Real.exp (-(N' : ℝ) / (16 * A)) :=
          mul_le_mul_of_nonneg_right (choose_le_exp N w₀ m hN2m) (Real.exp_pos _).le
      _ = Real.exp ((m : ℝ) * w₀ + -(N' : ℝ) / (16 * A)) := by rw [← Real.exp_add]
      _ ≤ Real.exp (n - 2 * (e278 * N / (32 * A))) := Real.exp_le_exp.2 hX2
  · -- the third term
    have h8 : 8 * ((b : ℝ) + 1) * N' * n ^ 2 = A * N' := by
      rw [hA]
      ring
    rw [h8]
    have hc1 : (m : ℝ) * w₁ - n ≤ n * (e4 * N) := by
      have h1 : (m : ℝ) * w₁ ≤ n * (e4 * N + 1) := mul_le_mul hmn hw₁ hw₁0 (by linarith)
      linarith
    have hsq : ((N : ℝ) / 2 * g) ^ 2 = e278 * (N : ℝ) ^ 2 / 4 := by
      rw [← hgg]
      ring
    have hq : 4 * (e278 * N / (32 * A)) ≤ ((N : ℝ) / 2 * g) ^ 2 / (A * N') := by
      have h1 : 4 * (e278 * N / (32 * A)) = e278 * N / 8 / A := by
        field_simp
        ring
      rw [hsq, h1, div_le_div_iff₀ hApos (by positivity)]
      have h2 := mul_le_mul_of_nonneg_left hN'hi (by positivity : (0 : ℝ) ≤ e278 * N * A)
      have h3 : (0 : ℝ) ≤ e278 * (N : ℝ) ^ 2 * A := by positivity
      nlinarith
    have hr : n * (e4 * N) ≤ 2 * (e278 * N / (32 * A)) := by
      rw [h2E, le_div_iff₀ hApos]
      have h1 : e4 * (n * A) ≤ e4 * (8 * n ^ 4) := mul_le_mul_of_nonneg_left hnA he4pos.le
      have h2 : e4 * (8 * n ^ 4) * 16 ≤ e278 := by
        have h3 := mul_le_mul_of_nonneg_left hn4 he4pos.le
        nlinarith
      have h4 := mul_le_mul_of_nonneg_right (h1.trans (by linarith : e4 * (8 * n ^ 4) ≤ e278 / 16))
        hNR.le
      nlinarith
    have hX3 : (m : ℝ) * w₁ + -((N : ℝ) / 2 * g) ^ 2 / (A * N') ≤
        n - 2 * (e278 * N / (32 * A)) := by
      rw [neg_div]
      linarith
    calc ((N.choose w₁ : ℕ) : ℝ) * Real.exp (-((N : ℝ) / 2 * g) ^ 2 / (A * N'))
        ≤ Real.exp ((m : ℝ) * w₁) * Real.exp (-((N : ℝ) / 2 * g) ^ 2 / (A * N')) :=
          mul_le_mul_of_nonneg_right (choose_le_exp N w₁ m hN2m) (Real.exp_pos _).le
      _ = Real.exp ((m : ℝ) * w₁ + -((N : ℝ) / 2 * g) ^ 2 / (A * N')) := by
          rw [← Real.exp_add]
      _ ≤ Real.exp (n - 2 * (e278 * N / (32 * A))) := Real.exp_le_exp.2 hX3
  · -- the factor of the local lemma
    have hb2 : ((b : ℝ) + 1) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by positivity) hb1 2
    have s1 : ((b : ℝ) + 1) ^ 2 * A ≤ n ^ 2 * (8 * n ^ 3) :=
      mul_le_mul hb2 hAle hApos.le (by positivity)
    have s3 : ((b : ℝ) + 1) ^ 2 * A * (128 * N') ≤ n ^ 2 * (8 * n ^ 3) * (256 * N) :=
      mul_le_mul s1 (by linarith) (by positivity) (by positivity)
    have s4 := mul_le_mul_of_nonneg_left s3 he3pos.le
    have s5 := mul_le_mul_of_nonneg_right p3 hNR.le
    have hmain : 4 * e3 * ((b : ℝ) + 1) ^ 2 * N' ≤ e278 * N / (32 * A) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  · -- the rate is large
    rw [le_div_iff₀ (by positivity)]
    have h1 : e278 * (64 * Real.exp (6 * t) * n ^ 4) ≤ e278 * N :=
      mul_le_mul_of_nonneg_left hNbig he278pos.le
    have h2 : 24 * (64 * n ^ 4) ≤ e278 * Real.exp (6 * t) * (64 * n ^ 4) :=
      mul_le_mul_of_nonneg_right he6 (by positivity)
    have h3 : (3 * n + 3) * (32 * A) ≤ 6 * n * (32 * (8 * n ^ 3)) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    nlinarith

end PartConditions

end Erdos1035Attempt

#print axioms Erdos1035Attempt.exp_mul_three_le
#print axioms Erdos1035Attempt.hsum_of
#print axioms Erdos1035Attempt.hsample_of
#print axioms Erdos1035Attempt.choose_le_exp
#print axioms Erdos1035Attempt.partBound_le
