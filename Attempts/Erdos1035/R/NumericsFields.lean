import E1035.NumericsPart

/-!
# Theorem R: the numerical conditions from a short list of inequalities

This is a part of the assembly of Theorem R (`POLYNOMIAL_BOUND.md`). It is not checked on its
own: it imports files of this folder that are compiled separately. See `README.md`.

The structure `Master` lists the inequalities between `n = m + 1`, `x = n ^ (1 / 10)`,
`t = 18 e ^ 16 x`, the number `r` of heavy steps and the numbers `b`, `b₂` of coordinates. The
theorem `exists_numCond_of_master` chooses the remaining parameters and proves `NumCond`.
-/

namespace Erdos1035Attempt

open Finset

section Fields

theorem const_mul_pow_le_pow {x : ℝ} (hx : 100 ≤ x) (a k : ℕ) (C : ℝ) (hC : C ≤ 100 ^ k) :
    C * x ^ a ≤ x ^ (a + k) := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  calc C * x ^ a ≤ 100 ^ k * x ^ a := mul_le_mul_of_nonneg_right hC (by positivity)
    _ ≤ x ^ k * x ^ a :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hx k) (by positivity)
    _ = x ^ (a + k) := by
        rw [pow_add]
        ring

theorem numCond_hthr (m b b₂ : ℕ) (ν L D : ℝ) (hbm : b ≤ m)
    (h : ν * L + (ν + 1) * D ≤ (b : ℝ) - b₂) :
    (2 : ℝ) ^ b₂ * 2 ^ (m - b) ≤ 2 ^ m * (2 : ℝ) ^ (-ν * L - (ν + 1) * D) := by
  have h1 : (2 : ℝ) ^ b₂ * 2 ^ (m - b) = (2 : ℝ) ^ ((b₂ : ℝ) + ((m : ℝ) - b)) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast, ← Nat.cast_sub hbm, Real.rpow_natCast]
  have h2 : (2 : ℝ) ^ m * (2 : ℝ) ^ (-ν * L - (ν + 1) * D) =
      (2 : ℝ) ^ ((m : ℝ) + (-ν * L - (ν + 1) * D)) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
  rw [h1, h2]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem numCond_hσ (ν σ : ℝ) (hν : 0 ≤ ν) (hσ : 0 < σ) :
    (1 + ν) * (2 : ℝ) ^ (-Real.logb 2 ((1 + ν) / σ)) ≤ σ := by
  have hpos : 0 < (1 + ν) / σ := by positivity
  rw [Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hpos]
  have h1 : (1 + ν) * ((1 + ν) / σ)⁻¹ = σ := by
    field_simp
  rw [h1]

/-- The two bounds for the kill events (the fields `hp` and `h8` of `NumCond`). -/
theorem numCond_kill (m r : ℕ) (x n t μ κ₁ : ℝ) (hn : n = (m : ℝ) + 1) (hx : 3 ≤ x)
    (hnpos : 0 < n) (ht : t = 18 * Real.exp 16 * x) (ht1 : 1 ≤ t) (hμ : μ = 18 * x / n)
    (hκ₁ : κ₁ = 1.01 * (1 / (3 * n * x ^ 3)))
    (hkill1 : 2 * Real.exp (3 * t) ≤ x ^ (3 * (r + 1)))
    (hkill2 : ((r : ℝ) + 1) * n ^ r * Real.exp (-15 * t) ≤ Real.exp (-3 * t) / 2) :
    killBound (m + 1) r μ κ₁ t ≤ Real.exp (-3 * t) ∧ killBound (m + 1) 0 μ κ₁ t ≤ 1 / 8 := by
  have hxpos : 0 < x := by linarith
  have hcast : ((m + 1 : ℕ) : ℝ) = n := by
    rw [hn]
    push_cast
    ring
  have key1 : n * κ₁ ≤ 1 / x ^ 3 := by
    have e : n * κ₁ = 1.01 / 3 * (1 / x ^ 3) := by
      rw [hκ₁]
      field_simp
    rw [e]
    have h1 : (0 : ℝ) ≤ 1 / x ^ 3 := by positivity
    linarith
  have key1nn : 0 ≤ n * κ₁ := by
    rw [hκ₁]
    positivity
  have key2 : Real.exp 1 * μ * n / t = Real.exp (-15) := by
    have e : Real.exp (-15) = Real.exp 1 / Real.exp 16 := by
      rw [← Real.exp_sub]
      norm_num
    have hK : Real.exp 16 ≠ 0 := (Real.exp_pos 16).ne'
    rw [e, hμ, ht]
    field_simp
  have key3 : Real.exp (-15) ^ t = Real.exp (-15 * t) := by
    rw [← Real.exp_mul]
  have hx3 : (1 : ℝ) / x ^ 3 ≤ 1 / 27 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (3 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx 3
    linarith
  have he15 : Real.exp (-15 * t) ≤ 1 / 16 := by
    have e : -15 * t = -(15 * t) := by ring
    rw [e]
    refine (exp_neg_le_inv_one_add (by positivity)).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  constructor
  · unfold killBound
    rw [hcast, key2, key3]
    have h1 : (n * κ₁) ^ (r + 1) ≤ Real.exp (-3 * t) / 2 := by
      have h2 : (n * κ₁) ^ (r + 1) ≤ (1 / x ^ 3) ^ (r + 1) := pow_le_pow_left₀ key1nn key1 _
      have h3 : (1 / x ^ 3) ^ (r + 1) = 1 / x ^ (3 * (r + 1)) := by
        rw [one_div, inv_pow, ← pow_mul, one_div]
      have h4 : 1 / x ^ (3 * (r + 1)) ≤ 1 / (2 * Real.exp (3 * t)) :=
        one_div_le_one_div_of_le (by positivity) hkill1
      have h5 : 1 / (2 * Real.exp (3 * t)) = Real.exp (-3 * t) / 2 := by
        have e : Real.exp (-3 * t) = (Real.exp (3 * t))⁻¹ := by
          rw [← Real.exp_neg]
          congr 1
          ring
        rw [e]
        field_simp
      rw [h3] at h2
      rw [h5] at h4
      exact h2.trans h4
    linarith
  · unfold killBound
    rw [hcast, key2, key3]
    simp only [zero_add, pow_one, Nat.cast_zero, pow_zero, mul_one, one_mul]
    linarith

/-- The conditions on the weights of the local lemma (the fields `hN2` and `hN3`). -/
theorem numCond_hN2 (m b : ℕ) (n t : ℝ) (hn : n = (m : ℝ) + 1) (hm : 2 ≤ m) (hbm : b ≤ m)
    (ht0 : 0 ≤ t) (ht9 : 2048 * n ^ 5 ≤ Real.exp (0.2 * t)) :
    4 * ((m : ℝ) + 1) ^ 2 * Real.exp (-3 * t) + ((b : ℝ) + 1) ^ 2 * Real.exp (-2 * n) ≤ 1 / 2 ∧
      (2 : ℝ) ^ b * Real.exp (-2 * n) ≤ 1 / 4 := by
  rw [← hn]
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hbR : (b : ℝ) ≤ m := by exact_mod_cast hbm
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hn3 : 3 ≤ n := by
    rw [hn]
    linarith
  have hn1 : 1 ≤ n := by linarith
  have hb1 : (b : ℝ) + 1 ≤ n := by
    rw [hn]
    linarith
  -- the first term
  have hE3 : Real.exp (-3 * t) * (2048 * n ^ 5) ≤ 1 := by
    have h1 : Real.exp (-3 * t) ≤ Real.exp (-(0.2 * t)) := Real.exp_le_exp.2 (by linarith)
    have h2 := mul_le_mul_of_nonneg_left ht9 (Real.exp_pos (-(0.2 * t))).le
    have h3 : Real.exp (-(0.2 * t)) * Real.exp (0.2 * t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h4 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2048 * n ^ 5)
    linarith
  have hn25 : n ^ 2 ≤ n ^ 5 := pow_le_pow_right₀ hn1 (by norm_num)
  have hfirst : 4 * n ^ 2 * Real.exp (-3 * t) ≤ 1 / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hn25 (Real.exp_pos (-3 * t)).le
    linarith
  -- the second term
  have hexp : 2 * n ≤ Real.exp n := by
    have h1 := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ n)
    nlinarith [sq_nonneg (n - 1)]
  have hexp2 : 4 * n ^ 2 ≤ Real.exp (2 * n) := by
    have h1 : Real.exp (2 * n) = Real.exp n * Real.exp n := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h1]
    nlinarith [mul_le_mul hexp hexp (by linarith) (Real.exp_pos n).le]
  have hE2 : Real.exp (-2 * n) * (4 * n ^ 2) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hexp2 (Real.exp_pos (-2 * n)).le
    have h2 : Real.exp (-2 * n) * Real.exp (2 * n) = 1 := by
      rw [← Real.exp_add]
      have : -2 * n + 2 * n = 0 := by ring
      rw [this, Real.exp_zero]
    linarith
  have hb2 : ((b : ℝ) + 1) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by positivity) hb1 2
  have hsecond : ((b : ℝ) + 1) ^ 2 * Real.exp (-2 * n) ≤ 1 / 4 := by
    have h1 := mul_le_mul_of_nonneg_right hb2 (Real.exp_pos (-2 * n)).le
    linarith
  refine ⟨by linarith, ?_⟩
  -- the number of the cells
  have h2b : (2 : ℝ) ^ b ≤ Real.exp n := by
    refine (two_pow_le_exp b).trans (Real.exp_le_exp.2 ?_)
    linarith
  have h3 : Real.exp n * Real.exp (-2 * n) = Real.exp (-n) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h4 : Real.exp (-n) ≤ 1 / 4 := by
    refine (exp_neg_le_inv_one_add (by linarith)).trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h5 := mul_le_mul_of_nonneg_right h2b (Real.exp_pos (-2 * n)).le
  linarith

end Fields

section MasterConditions

/-- **The inequalities from which the numerical conditions follow.** Here `n = m + 1`,
`x = n ^ (1 / 10)` and `t = 18 e ^ 16 x`; `r` is the number of heavy steps, and `b`, `b₂` are the
numbers of coordinates of a cell and of the threshold for a big part. -/
structure Master (m b b₂ r : ℕ) (x n t : ℝ) : Prop where
  hm : 2 ≤ m
  hn : n = (m : ℝ) + 1
  hx : x ^ 10 = n
  hx100 : 100 ≤ x
  ht : t = 18 * Real.exp 16 * x
  hr1 : 1 ≤ r
  hrx : (r : ℝ) + 1 ≤ x
  hkill1 : 2 * Real.exp (3 * t) ≤ x ^ (3 * (r + 1))
  hkill2 : ((r : ℝ) + 1) * n ^ r * Real.exp (-15 * t) ≤ Real.exp (-3 * t) / 2
  hbm : b ≤ m
  hs : Real.exp (5 * t) * n ^ 4 ≤ 2 ^ (m - b)
  hF3 : ((b : ℝ) + 1) * ((r : ℝ) + 1) * x ≤ n / 5120
  hthr : 101376 * x ^ 4 * ((r : ℝ) + 1) ^ 2 *
      Real.logb 2 (512 * ((r : ℝ) + 1) ^ 2 * Real.exp (5.39 * t)) +
    (101376 * x ^ 4 * ((r : ℝ) + 1) ^ 2 + 1) *
      Real.logb 2 (64 * (1 + 101376 * x ^ 4 * ((r : ℝ) + 1) ^ 2) * Real.exp t) ≤ (b : ℝ) - b₂
  hb₂ : 64 * Real.exp t ≤ 2 ^ b₂
  ht9 : 2048 * n ^ 5 ≤ Real.exp (0.2 * t)

set_option maxHeartbeats 1600000 in
-- The proof checks about forty-five conditions one after another.
/-- **The numerical conditions hold for a suitable choice of the remaining parameters.** -/
theorem exists_numCond_of_master {m b b₂ r : ℕ} {x n t : ℝ} (h : Master m b b₂ r x n t) :
    ∃ (a₀ z₁ z₂ : ℕ) (μ κ κ' κ₁ η₂ φ σ D ε p xmax : ℝ),
      NumCond m b b₂ a₀ z₁ z₂ r (2 * x / n) μ κ κ' κ₁ η₂ φ t σ D ε p xmax := by
  obtain ⟨hm, hn, hx, hx100, ht, hr1N, hrx, hkill1, hkill2, hbm, hs, hF3, hthr, hb₂, ht9⟩ := h
  -- basic facts
  have hxpos : 0 < x := by linarith only [hx100]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hnpos : 0 < n := by
    rw [hn]
    linarith only [hm0]
  have hn3 : 3 ≤ n := by
    rw [hn]
    linarith only [hm2]
  have hn1 : 1 ≤ n := by linarith only [hn3]
  have hmn : (m : ℝ) ≤ n := by
    rw [hn]
    linarith only
  have hK17 : 17 ≤ Real.exp 16 := by
    have := Real.add_one_le_exp (16 : ℝ)
    linarith only [this]
  have ht306 : 306 * x ≤ t := by
    rw [ht]
    nlinarith only [hK17, hxpos]
  have ht100 : 100 ≤ t := by linarith only [ht306, hx100]
  have ht0 : 0 ≤ t := by linarith only [ht100]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr1N
  have hrpos : (0 : ℝ) < (r : ℝ) + 1 := by linarith only [hr0]
  have hbR : (b : ℝ) ≤ m := by exact_mod_cast hbm
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hb1 : (b : ℝ) + 1 ≤ n := by
    rw [hn]
    linarith only [hbR]
  -- powers of `x`
  have h2000 : 2000 * x ≤ n := by
    rw [← hx]
    have := const_mul_pow_le_pow hx100 1 9 2000 (by norm_num)
    simpa using this
  have h7680 : 7680 * x ^ 5 ≤ n := by
    rw [← hx]
    have := const_mul_pow_le_pow hx100 5 5 7680 (by norm_num)
    simpa using this
  have h792 : 792 * x ^ 4 ≤ n ^ 3 := by
    rw [← hx, ← pow_mul]
    have := const_mul_pow_le_pow hx100 4 26 792 (by norm_num)
    simpa using this
  have h811008 : 811008 * x ^ 6 ≤ n ^ 3 := by
    rw [← hx, ← pow_mul]
    have := const_mul_pow_le_pow hx100 6 24 811008 (by norm_num)
    simpa using this
  have h800 : 800 * x ^ 2 ≤ n ^ 3 := by
    rw [← hx, ← pow_mul]
    have := const_mul_pow_le_pow hx100 2 28 800 (by norm_num)
    simpa using this
  have hn200000 : 200000 ≤ n := by linarith only [h2000, hx100]
  have hnn4 : n ≤ n ^ 4 := le_self_pow₀ hn1 (by norm_num)
  have hn3n4 : n ^ 3 * n = n ^ 4 := by ring
  -- the size of a cell
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = (2 : ℝ) ^ (m - b) := ⟨_, rfl⟩
  rw [← hsdef] at hs
  have hspos : 0 < s := by
    rw [hsdef]
    positivity
  have he5 : 1 ≤ Real.exp (5 * t) := Real.one_le_exp (by linarith only [ht0])
  have hsn4 : n ^ 4 ≤ s := le_trans (le_mul_of_one_le_left (by positivity) he5) hs
  have hs2m : s ≤ 2 ^ m := by
    rw [hsdef]
    exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le m b)
  have hsn : n ≤ s := hnn4.trans hsn4
  have hs200000 : 200000 ≤ s := hn200000.trans hsn
  -- the parameters
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 2 * x / n := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = 18 * x / n := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 / (3 * n * x ^ 3) := ⟨_, rfl⟩
  obtain ⟨η₂, hη₂⟩ : ∃ η₂ : ℝ, η₂ = 1 / (2 * ((r : ℝ) + 1)) := ⟨_, rfl⟩
  obtain ⟨κ', hκ'⟩ : ∃ κ' : ℝ, κ' = η₂ * κ / 132 := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = Real.exp (-5.39 * t) / 2 := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = Real.exp (-t) / 64 := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = 2 * δ / (η₂ / 16 * κ') := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 2 * σ + 2 * (1 / 2 ^ b₂) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by
    rw [hδ]
    positivity
  have hδn : δ * n = 2 * x := by
    rw [hδ]
    field_simp
  have hδ1000 : δ ≤ 1 / 1000 := by
    rw [hδ, div_le_div_iff₀ hnpos (by norm_num)]
    linarith only [h2000]
  have hμpos : 0 < μ := by
    rw [hμ]
    positivity
  have hμδ : μ = 9 * δ := by
    rw [hμ, hδ]
    ring
  have hμn : μ * n = 18 * x := by
    rw [hμ]
    field_simp
  have hμ12 : μ ≤ 1 / 2 := by
    rw [hμ, div_le_div_iff₀ hnpos (by norm_num)]
    linarith only [h2000, hxpos]
  have hκpos : 0 < κ := by
    rw [hκ]
    positivity
  have hκ3 : κ * (3 * n * x ^ 3) = 1 := by
    rw [hκ]
    field_simp
  have hκ1 : κ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 3 * n * x ^ 3 := by
      have h2 : (1 : ℝ) ≤ x ^ 3 := one_le_pow₀ (by linarith only [hx100])
      nlinarith only [h2, hn1]
    rw [hκ, div_le_one (by positivity)]
    exact h1
  have hη₂pos : 0 < η₂ := by
    rw [hη₂]
    positivity
  have hη₂r : ((r : ℝ) + 1) * η₂ = 1 / 2 := by
    rw [hη₂]
    field_simp
  have hη₂4 : η₂ ≤ 1 / 4 := by
    rw [hη₂, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hr1]
  have hη₂x : 1 ≤ η₂ * (2 * x) := by
    have h1 := mul_le_mul_of_nonneg_left hrx hη₂pos.le
    linarith only [h1, hη₂r]
  have hκ'pos : 0 < κ' := by
    rw [hκ']
    positivity
  have hφpos : 0 < φ := by
    rw [hφ]
    positivity
  have hσpos : 0 < σ := by
    rw [hσ]
    positivity
  have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [ht0])
  have hσ64 : σ ≤ 1 / 64 := by
    rw [hσ]
    linarith only [he1]
  have hνval : ν = 101376 * x ^ 4 * ((r : ℝ) + 1) ^ 2 := by
    rw [hν, hδ, hκ', hη₂, hκ]
    field_simp
    ring
  have hνnn : 0 ≤ ν := by
    rw [hνval]
    positivity
  have hνle : ν ≤ 101376 * x ^ 6 := by
    rw [hνval]
    have h1 : ((r : ℝ) + 1) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hrpos.le hrx 2
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 101376 * x ^ 4)
    calc 101376 * x ^ 4 * ((r : ℝ) + 1) ^ 2 ≤ 101376 * x ^ 4 * x ^ 2 := h2
      _ = 101376 * x ^ 6 := by ring
  have hb2inv : 1 / (2 : ℝ) ^ b₂ ≤ Real.exp (-t) / 64 := by
    have h1 : 1 / (2 : ℝ) ^ b₂ ≤ 1 / (64 * Real.exp t) :=
      one_div_le_one_div_of_le (by positivity) hb₂
    have h2 : 1 / (64 * Real.exp t) = Real.exp (-t) / 64 := by
      rw [Real.exp_neg]
      field_simp
    rw [h2] at h1
    exact h1
  have hεle : ε ≤ Real.exp (-t) / 16 := by
    rw [hε, hσ]
    linarith only [hb2inv]
  have hε16 : ε ≤ 1 / 16 := by linarith only [hεle, he1]
  have hεt : ε ≤ Real.exp (-t) := by
    have := Real.exp_pos (-t)
    linarith only [hεle, this]
  have hε0 : 0 ≤ ε := by
    rw [hε]
    positivity
  have hcast : ((m + 1 : ℕ) : ℝ) = n := by
    rw [hn]
    push_cast
    ring
  -- the kill bounds and the weights
  obtain ⟨hp, h8⟩ := numCond_kill m r x n t μ (1.01 * κ) hn (by linarith only [hx100]) hnpos ht
    (by linarith only [ht100]) hμ (by rw [hκ]) hkill1 hkill2
  obtain ⟨hN2, hN3⟩ := numCond_hN2 m b n t hn hm hbm ht0 ht9
  -- the pools
  have hceil1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 8.2 * δ * s)).le
  have hceil2 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ η₂ / 16 * κ * s)).le
  have hδs : δ * s * n = 2 * x * s := by
    rw [hδ]
    field_simp
  have hδs2 : 2 * x * n ^ 3 ≤ δ * s := by
    have h1 : 2 * x * n ^ 3 * n ≤ δ * s * n := by
      rw [hδs]
      have h2 := mul_le_mul_of_nonneg_left hsn4 (by positivity : (0 : ℝ) ≤ 2 * x)
      linarith only [h2, hn3n4, mul_assoc (2 * x) (n ^ 3) n]
    exact le_of_mul_le_mul_right h1 hnpos
  have hn3big : 27 ≤ n ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hn3 3
    linarith only [this]
  have hxn3 : 27 * x ≤ x * n ^ 3 := by
    have := mul_le_mul_of_nonneg_left hn3big hxpos.le
    linarith only [this]
  have hηκ : η₂ * κ ≤ 1 / 4 := by
    have := mul_le_mul hη₂4 hκ1 hκpos.le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    linarith only [this]
  have hηκs : η₂ / 16 * κ * s ≤ s / 64 := by
    have := mul_le_mul_of_nonneg_right hηκ hspos.le
    linarith only [this]
  -- `z₂` is large
  have hz2low : 74 * n ^ 2 * x ≤ η₂ / 16 * κ * s := by
    have e1 : η₂ / 16 * κ * s * (96 * n * x ^ 4) = η₂ * (2 * x) * (κ * (3 * n * x ^ 3)) * s := by
      ring
    have e2 : s ≤ η₂ / 16 * κ * s * (96 * n * x ^ 4) := by
      rw [e1, hκ3, mul_one]
      exact le_mul_of_one_le_left hspos.le hη₂x
    have e3 : 74 * n ^ 2 * x * (96 * n * x ^ 4) ≤ s := by
      have h1 := mul_le_mul_of_nonneg_left h7680 (by positivity : (0 : ℝ) ≤ n ^ 3)
      have h2 : 74 * n ^ 2 * x * (96 * n * x ^ 4) = 7104 * (n ^ 3 * x ^ 5) := by ring
      rw [h2]
      have h3 : (0 : ℝ) ≤ n ^ 3 * x ^ 5 := by positivity
      linarith only [h1, hsn4, hn3n4, h3]
    exact le_of_mul_le_mul_right (e3.trans e2) (by positivity)
  -- the sizes for the parts
  have hN₀ : 64 * Real.exp (6 * t) * ((m : ℝ) + 1) ^ 4 ≤ (2 : ℝ) ^ b₂ * 2 ^ (m - b) := by
    rw [← hn, ← hsdef]
    have h1 : Real.exp (6 * t) = Real.exp t * Real.exp (5 * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 := mul_le_mul hb₂ hs (by positivity) (by positivity)
    rw [h1]
    linarith only [h2, mul_assoc (64 * Real.exp t) (Real.exp (5 * t)) (n ^ 4),
      mul_assoc (64 : ℝ) (Real.exp t * Real.exp (5 * t)) (n ^ 4),
      mul_assoc (64 : ℝ) (Real.exp t) (Real.exp (5 * t))]
  have hQ4 : (m : ℝ) + 1 ≤ 1.28 * (η₂ / 16 / 8) ^ 2 *
      (Real.exp (-4 * t) * ((2 : ℝ) ^ b₂ * 2 ^ (m - b))) := by
    rw [← hn]
    have h1 : 64 * n ^ 4 ≤ Real.exp (-4 * t) * ((2 : ℝ) ^ b₂ * 2 ^ (m - b)) := by
      have h2 := mul_le_mul_of_nonneg_left hN₀ (Real.exp_pos (-4 * t)).le
      have h3 : Real.exp (-4 * t) * (64 * Real.exp (6 * t) * ((m : ℝ) + 1) ^ 4) =
          64 * Real.exp (2 * t) * n ^ 4 := by
        have h4 : Real.exp (-4 * t) * Real.exp (6 * t) = Real.exp (2 * t) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [← hn, ← h4]
        ring
      have h5 : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith only [ht0])
      have h6 : 64 * n ^ 4 ≤ 64 * Real.exp (2 * t) * n ^ 4 := by
        have := mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ 64 * n ^ 4)
        linarith only [this]
      rw [h3] at h2
      exact h6.trans h2
    have h7 : 1 / (256 * x) ≤ η₂ / 16 / 8 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hη₂x]
    have h8' : (1 / (256 * x)) ^ 2 ≤ (η₂ / 16 / 8) ^ 2 := pow_le_pow_left₀ (by positivity) h7 2
    have h9 : n ≤ 1.28 * (1 / (256 * x)) ^ 2 * (64 * n ^ 4) := by
      have e : 1.28 * (1 / (256 * x)) ^ 2 * (64 * n ^ 4) = n ^ 4 / (800 * x ^ 2) := by
        field_simp
        ring
      rw [e, le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left h800 hnpos.le
      linarith only [this, hn3n4, mul_comm n (n ^ 3)]
    calc n ≤ 1.28 * (1 / (256 * x)) ^ 2 * (64 * n ^ 4) := h9
      _ ≤ 1.28 * (η₂ / 16 / 8) ^ 2 * (Real.exp (-4 * t) * ((2 : ℝ) ^ b₂ * 2 ^ (m - b))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h8' (by norm_num)) h1 (by positivity)
            (by positivity)
  have hμt : 2 * μ * ((m : ℝ) + 1) ≤ t / 2 := by
    rw [← hn]
    linarith only [hμn, ht306, hxpos]
  have hpart := hpart_of m b μ t ε (η₂ / 16 / 8) ((2 : ℝ) ^ b₂ * 2 ^ (m - b))
    (by rw [← hn]; exact hb1) ht100 hε16 hμpos.le hμ12 hμt hN₀ hQ4 (by rw [← hn]; exact ht9)
  -- the identities for the threshold
  have hLarg : 2 / (η₂ / 16 * (η₂ * φ / 2)) = 512 * ((r : ℝ) + 1) ^ 2 * Real.exp (5.39 * t) := by
    have e : Real.exp (-5.39 * t) = (Real.exp (5.39 * t))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    have hE : Real.exp (5.39 * t) ≠ 0 := (Real.exp_pos _).ne'
    rw [hφ, hη₂, e]
    field_simp
    ring
  have hDarg : (1 + ν) / σ = 64 * (1 + 101376 * x ^ 4 * ((r : ℝ) + 1) ^ 2) * Real.exp t := by
    have hE : Real.exp t ≠ 0 := (Real.exp_pos _).ne'
    rw [hσ, hνval, Real.exp_neg]
    field_simp
  have h160 : 10 * δ / (η₂ / 16) = 640 * x * ((r : ℝ) + 1) / n := by
    rw [hδ, hη₂]
    field_simp
    ring
  have hF3' : ((b : ℝ) + 1) * (640 * x * ((r : ℝ) + 1) / n) ≤ 1 / 8 := by
    have e : ((b : ℝ) + 1) * (640 * x * ((r : ℝ) + 1) / n) =
        640 * (((b : ℝ) + 1) * ((r : ℝ) + 1) * x) / n := by ring
    rw [e, div_le_iff₀ hnpos]
    linarith only [hF3]
  have hbν : ((b : ℝ) + 1) * ν ≤ 2 ^ m / 8 := by
    have h1 := mul_le_mul hb1 hνle hνnn hnpos.le
    have h2 := mul_le_mul_of_nonneg_left h811008 hnpos.le
    linarith only [h1, h2, hsn4, hs2m, hn3n4, mul_comm n (n ^ 3),
      mul_assoc n (101376 : ℝ) (x ^ 6), mul_left_comm n (811008 : ℝ) (x ^ 6)]
  have h2m0 : (0 : ℝ) < 2 ^ m := by positivity
  refine ⟨⌈17 * n / η₂⌉₊, ⌈8.2 * δ * s⌉₊, ⌈η₂ / 16 * κ * s⌉₊, μ, κ, κ', 1.01 * κ, η₂, φ, σ,
    Real.logb 2 ((1 + ν) / σ), ε, Real.exp (-3 * t), Real.exp (-2 * n), ?_⟩
  rw [← hδ]
  refine {
    hb := hbm
    hm := hm
    hδ := hδpos.le
    hη₂ := hη₂pos
    hη₂' := hη₂4
    hκ' := hκ'pos
    hκ'M := ?hκ'M
    hφ := hφpos
    hD := ?hD
    hσ0 := hσpos.le
    hσ := ?hσ
    hthr := ?hthr
    hκ := hκpos
    hF3a := ?hF3a
    hF3b := ?hF3b
    hz1a := ?hz1a
    hz1b := ?hz1b
    hz2a := ?hz2a
    hz2b := ?hz2b
    hz2c := ?hz2c
    hsum := ?hsum
    hsample := ?hsample
    hμ := hμpos
    hμ1 := by linarith only [hμ12]
    hκ₁ := by positivity
    hη₂r := by linarith only [hη₂r]
    ht := ?ht
    hεdef := hε.ge
    hε16 := hε16
    hεt := hεt
    hz₁ := ?hz₁
    hκs := ?hκs
    hφt := hφ.le
    hrη := ?hrη
    hr4 := ?hr4
    hp0 := (Real.exp_pos _).le
    hp := hp
    h8 := h8
    hx := (Real.exp_pos _).le
    hN2 := hN2
    hN3 := hN3
    hpart := ?hpart }
  case hκ'M =>
    have e : κ' * (792 * n * x ^ 4) = η₂ * (2 * x) * (κ * (3 * n * x ^ 3)) := by
      rw [hκ']
      ring
    have h1 : 1 ≤ κ' * (792 * n * x ^ 4) := by
      rw [e, hκ3, mul_one]
      exact hη₂x
    have h2 : 792 * n * x ^ 4 ≤ 2 ^ m := by
      have h3 := mul_le_mul_of_nonneg_left h792 hnpos.le
      linarith only [h3, hsn4, hs2m, hn3n4, mul_comm n (n ^ 3), mul_left_comm n (792 : ℝ) (x ^ 4),
        mul_assoc (792 : ℝ) n (x ^ 4)]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hκ'pos.le)
  case hD =>
    refine Real.logb_nonneg (by norm_num) ?_
    rw [le_div_iff₀ hσpos]
    linarith only [hσ64, hνnn]
  case hσ =>
    rw [← hν]
    exact numCond_hσ ν σ hνnn hσpos
  case hthr =>
    rw [← hν]
    refine numCond_hthr m b b₂ ν _ _ hbm ?_
    rw [hLarg, hDarg, hνval]
    exact hthr
  case hF3a =>
    rw [← hν, h160]
    have h1 := mul_le_mul_of_nonneg_right hF3' h2m0.le
    linarith only [h1, hbν]
  case hF3b =>
    have e : ((b : ℝ) + 1) * ((1 + ε) * (10 / (η₂ / 16) * (δ * 2 ^ m))) =
        (1 + ε) * (((b : ℝ) + 1) * (10 * δ / (η₂ / 16)) * 2 ^ m) := by ring
    rw [e, h160]
    have h1 := mul_le_mul_of_nonneg_right hF3' h2m0.le
    have h2 : (0 : ℝ) ≤ ((b : ℝ) + 1) * (640 * x * ((r : ℝ) + 1) / n) * 2 ^ m := by positivity
    have h3 := mul_le_mul_of_nonneg_right
      (by linarith only [hε16] : 1 + ε ≤ 17 / 16) h2
    linarith only [h1, h3, h2m0]
  case hz1a =>
    rw [← hsdef]
    exact Nat.le_ceil _
  case hz1b =>
    have h1 : (50 : ℝ) * (⌈8.2 * δ * s⌉₊ : ℝ) ≤ 2 ^ m := by
      have h2 := mul_le_mul_of_nonneg_right hδ1000 hspos.le
      linarith only [hceil1, h2, hs200000, hs2m]
    exact_mod_cast h1
  case hz2a =>
    rw [← hsdef]
    refine le_trans ?_ (Nat.le_ceil _)
    rw [hκ']
    have h1 : (0 : ℝ) ≤ η₂ * κ * s := by positivity
    linarith only [h1]
  case hz2b =>
    have h1 : (50 : ℝ) * (⌈η₂ / 16 * κ * s⌉₊ : ℝ) ≤ 2 ^ m := by
      linarith only [hceil2, hηκs, hs200000, hs2m]
    exact_mod_cast h1
  case hz2c =>
    intro c hc
    rw [← hsdef]
    exact Nat.lt_ceil.1 hc
  case hsum =>
    refine hsum_of m b _ _ _ ?_ ?_
    · have h1 : ((2 * (m + b + 2) : ℕ) : ℝ) ≤ 8.2 * δ * s := by
        push_cast
        have h2 : 2 * n ≤ δ * s := by
          have h3 : 2 * n ≤ 2 * x * n ^ 3 := by
            have h4 : n ≤ x * n ^ 3 :=
              (le_self_pow₀ hn1 (by norm_num)).trans
                (le_mul_of_one_le_left (by positivity) (by linarith only [hx100]))
            linarith only [h4]
          exact h3.trans hδs2
        linarith only [h2, hbR, hmn, hn]
      exact_mod_cast h1.trans (Nat.le_ceil _)
    · have ha₀ := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 17 * n / η₂)).le
      have h17 : 17 * n / η₂ = 34 * n * ((r : ℝ) + 1) := by
        rw [hη₂]
        field_simp
        ring
      have ha₀' : (⌈17 * n / η₂⌉₊ : ℝ) ≤ 35 * n * x := by
        have h1 := mul_le_mul_of_nonneg_left hrx (by positivity : (0 : ℝ) ≤ 34 * n)
        have h2 : 1 ≤ n * x := by nlinarith only [hn1, hx100]
        linarith only [ha₀, h1, h2, h17]
      have h1 : ((2 * (m + b + m * ⌈17 * n / η₂⌉₊ + 2) : ℕ) : ℝ) ≤ η₂ / 16 * κ * s := by
        push_cast
        refine le_trans ?_ hz2low
        have h2 : (m : ℝ) * (⌈17 * n / η₂⌉₊ : ℝ) ≤ n * (35 * n * x) :=
          mul_le_mul hmn ha₀' (Nat.cast_nonneg _) hnpos.le
        have h3 : n ≤ n ^ 2 * x := by nlinarith only [hn1, hx100]
        linarith only [h2, h3, hbR, hmn, hn]
      exact_mod_cast h1.trans (Nat.le_ceil _)
  case hsample =>
    refine hsample_of m _ η₂ hη₂pos ?_
    rw [← hn]
    exact Nat.le_ceil _
  case ht =>
    rw [hcast, hμn]
    linarith only [ht306, hxpos]
  case hz₁ =>
    rw [← hsdef, hμδ]
    have h1 : δ * (m : ℝ) ≤ 2 * x := by
      have := mul_le_mul_of_nonneg_left hmn hδpos.le
      linarith only [this, hδn]
    linarith only [hceil1, hδs2, h1, hxn3, hx100]
  case hκs =>
    rw [← hsdef]
    have h1 : 0 ≤ 0.01 * s - 1.01 * (m : ℝ) := by
      have h2 : 101 * n ≤ n ^ 4 := by
        have := mul_le_mul_of_nonneg_right hn3big hnpos.le
        nlinarith only [this, hn3n4, hn200000, hnpos, hn3big,
          mul_le_mul_of_nonneg_right (by linarith only [hn200000] : (101 : ℝ) ≤ n) hnpos.le,
          hnn4]
      linarith only [h2, hsn4, hmn]
    have h2 := mul_nonneg hκpos.le h1
    linarith only [h2]
  case hrη =>
    linarith only [hη₂r, hε16]
  case hr4 =>
    linarith only [hη₂r, hη₂pos]
  case hpart =>
    have e : Real.exp (-2 * n) = Real.exp (-2 * ((m : ℝ) + 1)) := by rw [hn]
    rw [e]
    exact hpart

end MasterConditions

end Erdos1035Attempt

#print axioms Erdos1035Attempt.numCond_hthr
#print axioms Erdos1035Attempt.numCond_hσ
#print axioms Erdos1035Attempt.numCond_kill
#print axioms Erdos1035Attempt.numCond_hN2
#print axioms Erdos1035Attempt.exists_numCond_of_master
