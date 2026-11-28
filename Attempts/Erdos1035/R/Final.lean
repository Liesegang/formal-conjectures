import E1035.NumericsFields

/-!
# Theorem R: a spanning hypercube under minimum degree `(1 - n ^ (-9 / 10)) * 2 ^ n`

This is the last part of the assembly of Theorem R (`POLYNOMIAL_BOUND.md`). It is not checked on
its own: it imports files of this folder that are compiled separately. See `README.md`.

**This does not prove Erdős 1035**, which asks for a constant in place of `n ^ (-9 / 10)`.

The theorem `exists_master` shows that the inequalities `Master` hold when `x = n ^ (1 / 10)` is
large; the threshold is not explicit and is much larger than the `10 ^ 351` of
`POLYNOMIAL_BOUND.md`.
-/

namespace Erdos1035Attempt

open Finset

section Final

theorem logb_two_le {y c : ℝ} (hy : 0 < y) (hc : 0 ≤ c) (h : y ≤ Real.exp (0.69 * c)) :
    Real.logb 2 y ≤ c := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) hy, Real.rpow_def_of_pos (by norm_num)]
  refine h.trans (Real.exp_le_exp.2 ?_)
  have h2 := Real.log_two_gt_d9
  nlinarith only [h2, hc]

set_option maxHeartbeats 1600000 in
-- The proof checks the fifteen inequalities of `Master` one after another.
/-- **The inequalities `Master` hold when `x` is large**: for `log x ≥ 20 e ^ 16` and
`x ≥ 2 · 10 ^ 11 · e ^ 16` there are `r`, `b₂` and `b` with all the inequalities. -/
theorem exists_master (m : ℕ) (x : ℝ) (hm : 2 ≤ m) (hx : x ^ 10 = (m : ℝ) + 1)
    (hlog : 20 * Real.exp 16 ≤ Real.log x) (hbig : 200000000000 * Real.exp 16 ≤ x) :
    ∃ b b₂ r : ℕ, Master m b b₂ r x ((m : ℝ) + 1) (18 * Real.exp 16 * x) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Real.exp 16 := ⟨_, rfl⟩
  rw [← hK] at hlog hbig ⊢
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (m : ℝ) + 1 := ⟨_, rfl⟩
  rw [← hn] at hx ⊢
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 18 * K * x := ⟨_, rfl⟩
  rw [← ht]
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Real.log x := ⟨_, rfl⟩
  rw [← hu] at hlog
  -- basic facts
  have hK17 : 17 ≤ K := by
    rw [hK]
    have := Real.add_one_le_exp (16 : ℝ)
    linarith only [this]
  have hKpos : 0 < K := by linarith only [hK17]
  have hx11 : 200000000000 * 17 ≤ x := by linarith only [hbig, hK17]
  have hxpos : 0 < x := by linarith only [hx11]
  have hx1 : 1 ≤ x := by linarith only [hx11]
  have hx100 : 100 ≤ x := by linarith only [hx11]
  have hux : u ≤ x := by
    rw [hu]
    have := Real.log_le_sub_one_of_pos hxpos
    linarith only [this]
  have hu0 : 0 < u := by linarith only [hlog, hKpos]
  have hexpu : Real.exp u = x := by
    rw [hu]
    exact Real.exp_log hxpos
  have hxexp : x ≤ Real.exp x := by
    have := Real.add_one_le_exp x
    linarith only [this]
  have hKx17 : 17 * x ≤ K * x := mul_le_mul_of_nonneg_right hK17 hxpos.le
  have hKx : 1 ≤ K * x := by linarith only [hKx17, hx1]
  have htKx : t = 18 * (K * x) := by
    rw [ht]
    ring
  have ht306 : 306 * x ≤ t := by linarith only [htKx, hKx17]
  have ht0 : 0 < t := by linarith only [ht306, hxpos]
  have ht1 : 1 ≤ t := by linarith only [ht306, hx1]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hnpos : 0 < n := by
    rw [hn]
    linarith only [hm0]
  have hlog2 := Real.log_two_gt_d9
  have hpowexp : ∀ k : ℕ, x ^ k = Real.exp ((k : ℝ) * u) := fun k => by
    rw [Real.exp_nat_mul, hexpu]
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith only [this]
  -- the number of heavy steps
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 19 * K * x / u := ⟨_, rfl⟩
  have hypos : 0 < y := by
    rw [hy]
    positivity
  have hyu : y * u = 19 * (K * x) := by
    rw [hy]
    field_simp
  have hy19 : y ≤ 19 / 20 * x := by
    have h1 := mul_le_mul_of_nonneg_left hlog hypos.le
    have h2 : 20 * y * K ≤ 19 * x * K := by linarith only [h1, hyu]
    have h3 := le_of_mul_le_mul_right h2 hKpos
    linarith only [h3]
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = ⌈y⌉₊ := ⟨_, rfl⟩
  have hyr : y ≤ r := by
    rw [hr]
    exact Nat.le_ceil y
  have hry : (r : ℝ) < y + 1 := by
    rw [hr]
    exact Nat.ceil_lt_add_one hypos.le
  have hr1N : 1 ≤ r := by
    rw [hr]
    exact Nat.ceil_pos.2 hypos
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hrpos : (0 : ℝ) < (r : ℝ) + 1 := by linarith only [hr0]
  have hrx : (r : ℝ) + 1 ≤ x := by linarith only [hry, hy19, hx11]
  have hru_lo : 19 * (K * x) + u ≤ ((r : ℝ) + 1) * u := by
    have h1 := mul_le_mul_of_nonneg_right hyr hu0.le
    linarith only [h1, hyu]
  have hru_hi : (r : ℝ) * u ≤ 19 * (K * x) + u := by
    have h1 := mul_le_mul_of_nonneg_right hry.le hu0.le
    linarith only [h1, hyu]
  have hkill1 : 2 * Real.exp (3 * t) ≤ x ^ (3 * (r + 1)) := by
    rw [hpowexp]
    calc 2 * Real.exp (3 * t) ≤ Real.exp 1 * Real.exp (3 * t) :=
          mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
      _ = Real.exp (1 + 3 * t) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (((3 * (r + 1) : ℕ) : ℝ) * u) := Real.exp_le_exp.2 (by
          push_cast
          linarith only [hru_lo, htKx, hKx, hu0])
  have he1 : Real.exp (-1) ≤ 1 / 2 := by
    calc Real.exp (-1) ≤ 1 / (1 + 1) := exp_neg_le_inv_one_add (by norm_num)
      _ = 1 / 2 := by norm_num
  have hkill2 : ((r : ℝ) + 1) * n ^ r * Real.exp (-15 * t) ≤ Real.exp (-3 * t) / 2 := by
    have hnr : n ^ r = Real.exp (((10 * r : ℕ) : ℝ) * u) := by
      rw [← hx, ← pow_mul, hpowexp]
    have hr1x : (r : ℝ) + 1 ≤ Real.exp x := hrx.trans hxexp
    rw [hnr]
    calc ((r : ℝ) + 1) * Real.exp (((10 * r : ℕ) : ℝ) * u) * Real.exp (-15 * t)
        ≤ Real.exp x * Real.exp (((10 * r : ℕ) : ℝ) * u) * Real.exp (-15 * t) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hr1x (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (x + ((10 * r : ℕ) : ℝ) * u + -15 * t) := by
          rw [Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (-3 * t + -1) := Real.exp_le_exp.2 (by
          push_cast
          linarith only [hru_hi, htKx, hKx17, hux, hx1])
      _ = Real.exp (-3 * t) * Real.exp (-1) := Real.exp_add _ _
      _ ≤ Real.exp (-3 * t) / 2 := by
          have := mul_le_mul_of_nonneg_left he1 (Real.exp_pos (-3 * t)).le
          linarith only [this]
  have ht9 : 2048 * n ^ 5 ≤ Real.exp (0.2 * t) := by
    have h2048 : (2048 : ℝ) ≤ Real.exp 11 := by
      have := two_pow_le_exp 11
      norm_num at this
      exact this
    have hn5 : n ^ 5 = Real.exp (((10 * 5 : ℕ) : ℝ) * u) := by
      rw [← hx, ← pow_mul, hpowexp]
    rw [hn5]
    calc 2048 * Real.exp (((10 * 5 : ℕ) : ℝ) * u)
        ≤ Real.exp 11 * Real.exp (((10 * 5 : ℕ) : ℝ) * u) :=
          mul_le_mul_of_nonneg_right h2048 (Real.exp_pos _).le
      _ = Real.exp (11 + ((10 * 5 : ℕ) : ℝ) * u) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (0.2 * t) := Real.exp_le_exp.2 (by
          push_cast
          linarith only [hux, htKx, hKx17, hx1])
  -- the threshold for a big part
  obtain ⟨b₂, hb₂def⟩ : ∃ b₂ : ℕ, b₂ = ⌈Real.logb 2 (64 * Real.exp t)⌉₊ := ⟨_, rfl⟩
  have h64pos : 0 < 64 * Real.exp t := by positivity
  have h64one : 1 ≤ 64 * Real.exp t := by
    have := Real.one_le_exp ht0.le
    linarith only [this]
  have h64 : (64 : ℝ) ≤ Real.exp 6 := by
    have := two_pow_le_exp 6
    norm_num at this
    exact this
  have hb₂ : 64 * Real.exp t ≤ (2 : ℝ) ^ b₂ := by
    calc 64 * Real.exp t = (2 : ℝ) ^ (Real.logb 2 (64 * Real.exp t)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) h64pos).symm
      _ ≤ (2 : ℝ) ^ ((b₂ : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          rw [hb₂def]
          exact Nat.le_ceil _)
      _ = (2 : ℝ) ^ b₂ := Real.rpow_natCast 2 b₂
  have hb₂le : (b₂ : ℝ) ≤ 2 * t + 1 := by
    have h1 : Real.logb 2 (64 * Real.exp t) ≤ 2 * t :=
      logb_two_le h64pos (by linarith only [ht0]) (by
        calc 64 * Real.exp t ≤ Real.exp 6 * Real.exp t :=
              mul_le_mul_of_nonneg_right h64 (Real.exp_pos _).le
          _ = Real.exp (6 + t) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (0.69 * (2 * t)) := Real.exp_le_exp.2 (by linarith only [ht306, hx11]))
    have h2 := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h64one)
    rw [hb₂def]
    linarith only [h1, h2]
  -- the depth of the decomposition
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = 101376 * x ^ 4 * ((r : ℝ) + 1) ^ 2 := ⟨_, rfl⟩
  have hνpos : 0 < ν := by
    rw [hν]
    positivity
  have hν1 : 101376 ≤ ν := by
    rw [hν]
    have h1 : (1 : ℝ) ≤ x ^ 4 := one_le_pow₀ hx1
    have h2 : (1 : ℝ) ≤ ((r : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith only [hr0])
    have h3 := mul_le_mul h1 h2 (by norm_num) (by positivity)
    linarith only [h3]
  have hν6 : ν ≤ 101376 * x ^ 6 := by
    rw [hν]
    have h1 : ((r : ℝ) + 1) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hrpos.le hrx 2
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 101376 * x ^ 4)
    calc 101376 * x ^ 4 * ((r : ℝ) + 1) ^ 2 ≤ 101376 * x ^ 4 * x ^ 2 := h2
      _ = 101376 * x ^ 6 := by ring
  have hLarg1 : 1 ≤ 512 * ((r : ℝ) + 1) ^ 2 * Real.exp (5.39 * t) := by
    have h1 : (1 : ℝ) ≤ ((r : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith only [hr0])
    have h2 : (1 : ℝ) ≤ Real.exp (5.39 * t) := Real.one_le_exp (by linarith only [ht0])
    have h3 := mul_le_mul h1 h2 (by norm_num) (by positivity)
    linarith only [h3]
  have hL : Real.logb 2 (512 * ((r : ℝ) + 1) ^ 2 * Real.exp (5.39 * t)) ≤ 8 * t := by
    refine logb_two_le (by positivity) (by linarith only [ht0]) ?_
    have h512 : (512 : ℝ) ≤ Real.exp 9 := by
      have := two_pow_le_exp 9
      norm_num at this
      exact this
    have hr2 : ((r : ℝ) + 1) ^ 2 ≤ Real.exp (2 * x) := by
      have h1 : ((r : ℝ) + 1) ^ 2 ≤ (Real.exp x) ^ 2 :=
        pow_le_pow_left₀ hrpos.le (hrx.trans hxexp) 2
      have h2 : (Real.exp x) ^ 2 = Real.exp (2 * x) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [h2] at h1
      exact h1
    calc 512 * ((r : ℝ) + 1) ^ 2 * Real.exp (5.39 * t)
        ≤ Real.exp 9 * Real.exp (2 * x) * Real.exp (5.39 * t) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h512 hr2 (by positivity) (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = Real.exp (9 + 2 * x + 5.39 * t) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (0.69 * (8 * t)) := Real.exp_le_exp.2 (by linarith only [ht306, hx1])
  have hDarg1 : 1 ≤ 64 * (1 + ν) * Real.exp t := by
    have h2 : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp ht0.le
    have h3 := mul_le_mul (by linarith only [hνpos] : (1 : ℝ) ≤ 1 + ν) h2 (by norm_num)
      (by positivity)
    linarith only [h3]
  have hD : Real.logb 2 (64 * (1 + ν) * Real.exp t) ≤ 3 * t := by
    refine logb_two_le (by positivity) (by linarith only [ht0]) ?_
    have hν' : 1 + ν ≤ Real.exp (18 + 6 * x) := by
      have h101376 : (101376 : ℝ) ≤ Real.exp 17 := by
        have := two_pow_le_exp 17
        norm_num at this
        linarith only [this]
      have hx6 : x ^ 6 ≤ Real.exp (6 * x) := by
        have h1 : x ^ 6 ≤ (Real.exp x) ^ 6 := pow_le_pow_left₀ hxpos.le hxexp 6
        have h2 : (Real.exp x) ^ 6 = Real.exp (6 * x) := by
          rw [← Real.exp_nat_mul]
          norm_num
        rw [h2] at h1
        exact h1
      have h3 : ν ≤ Real.exp 17 * Real.exp (6 * x) :=
        hν6.trans (mul_le_mul h101376 hx6 (by positivity) (Real.exp_pos _).le)
      have h4 : Real.exp 17 * Real.exp (6 * x) = Real.exp (17 + 6 * x) := (Real.exp_add _ _).symm
      have h5 : (1 : ℝ) ≤ Real.exp (17 + 6 * x) := Real.one_le_exp (by linarith only [hx1])
      have h6 : Real.exp (18 + 6 * x) = Real.exp 1 * Real.exp (17 + 6 * x) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h7 := mul_le_mul_of_nonneg_right h2e
        (by linarith only [h5] : (0 : ℝ) ≤ Real.exp (17 + 6 * x))
      rw [h6]
      linarith only [h3, h4, h5, h7]
    calc 64 * (1 + ν) * Real.exp t
        ≤ Real.exp 6 * Real.exp (18 + 6 * x) * Real.exp t :=
          mul_le_mul_of_nonneg_right (mul_le_mul h64 hν' (by positivity) (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = Real.exp (6 + (18 + 6 * x) + t) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (0.69 * (3 * t)) := Real.exp_le_exp.2 (by linarith only [ht306, hx1])
  -- the number of coordinates of a cell
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W =
      ν * Real.logb 2 (512 * ((r : ℝ) + 1) ^ 2 * Real.exp (5.39 * t)) +
        (ν + 1) * Real.logb 2 (64 * (1 + ν) * Real.exp t) := ⟨_, rfl⟩
  have hL0 := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hLarg1
  have hD0 := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hDarg1
  have hW0 : 0 ≤ W := by
    rw [hW]
    exact add_nonneg (mul_nonneg hνpos.le hL0) (mul_nonneg (by linarith only [hνpos]) hD0)
  have hWle : W ≤ 11 * ν * t + 3 * t := by
    rw [hW]
    have h1 := mul_le_mul_of_nonneg_left hL hνpos.le
    have h2 := mul_le_mul_of_nonneg_left hD (by linarith only [hνpos] : (0 : ℝ) ≤ ν + 1)
    linarith only [h1, h2]
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = b₂ + ⌈W⌉₊ := ⟨_, rfl⟩
  have hbcast : (b : ℝ) = b₂ + (⌈W⌉₊ : ℝ) := by
    rw [hb]
    push_cast
    ring
  have hceilW := Nat.le_ceil W
  have hceilW' := (Nat.ceil_lt_add_one hW0).le
  have hb13 : (b : ℝ) + 1 ≤ 13 * ν * t := by
    have h1 := mul_le_mul_of_nonneg_right hν1 ht0.le
    linarith only [hbcast, hceilW', hWle, hb₂le, h1, ht1]
  have hthr : 101376 * x ^ 4 * ((r : ℝ) + 1) ^ 2 *
      Real.logb 2 (512 * ((r : ℝ) + 1) ^ 2 * Real.exp (5.39 * t)) +
    (101376 * x ^ 4 * ((r : ℝ) + 1) ^ 2 + 1) *
      Real.logb 2 (64 * (1 + 101376 * x ^ 4 * ((r : ℝ) + 1) ^ 2) * Real.exp t) ≤ (b : ℝ) - b₂ := by
    rw [← hν, ← hW, hbcast]
    linarith only [hceilW]
  have hF3 : ((b : ℝ) + 1) * ((r : ℝ) + 1) * x ≤ n / 5120 := by
    have h1 : 13 * ν * t ≤ 23721984 * K * x ^ 7 := by
      have h2 := mul_le_mul_of_nonneg_right hν6 ht0.le
      rw [ht] at h2 ⊢
      linarith only [h2]
    have h3 : ((b : ℝ) + 1) * ((r : ℝ) + 1) ≤ 23721984 * K * x ^ 7 * x :=
      mul_le_mul (hb13.trans h1) hrx hrpos.le (by positivity)
    have h4 := mul_le_mul_of_nonneg_right h3 hxpos.le
    have h5 : 23721984 * K * x ^ 7 * x * x * 5120 ≤ n := by
      rw [← hx]
      have h6 : 5120 * 23721984 * K ≤ x := by linarith only [hbig, hKpos]
      have h7 := mul_le_mul_of_nonneg_right h6 (by positivity : (0 : ℝ) ≤ x ^ 9)
      linarith only [h7]
    rw [le_div_iff₀ (by norm_num)]
    linarith only [h4, h5]
  have hbn : (b : ℝ) + 1 ≤ n / 5120 := by
    have h1 : 1 ≤ ((r : ℝ) + 1) * x :=
      one_le_mul_of_one_le_of_one_le (by linarith only [hr0]) hx1
    have h2 := mul_le_mul_of_nonneg_left h1
      (by linarith only [Nat.cast_nonneg (α := ℝ) b] : (0 : ℝ) ≤ (b : ℝ) + 1)
    linarith only [h2, hF3, mul_assoc ((b : ℝ) + 1) ((r : ℝ) + 1) x]
  have hbm : b ≤ m := by
    have h2 : (b : ℝ) ≤ m := by
      rw [hn] at hbn
      linarith only [hbn, hm0]
    exact_mod_cast h2
  have hs : Real.exp (5 * t) * n ^ 4 ≤ (2 : ℝ) ^ (m - b) := by
    have h2 : (2 : ℝ) ^ (m - b) = Real.exp (((m - b : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hn4 : n ^ 4 = Real.exp (((10 * 4 : ℕ) : ℝ) * u) := by
      rw [← hx, ← pow_mul, hpowexp]
    rw [h2, hn4, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [Nat.cast_sub hbm]
    push_cast
    have h3 : n / 2 ≤ (m : ℝ) - b := by
      rw [hn] at hbn ⊢
      linarith only [hbn, hm0]
    have h4 : n / 2 * 0.69 ≤ ((m : ℝ) - b) * Real.log 2 :=
      mul_le_mul h3 (by linarith only [hlog2]) (by norm_num) (by linarith only [h3, hnpos])
    have h5 : 400 * (K * x) ≤ n := by
      rw [← hx]
      have h6 : x ^ 2 ≤ x ^ 10 := pow_le_pow_right₀ hx1 (by norm_num)
      have h7 := mul_le_mul_of_nonneg_right hbig hxpos.le
      linarith only [h6, h7, mul_pos hKpos hxpos]
    linarith only [h4, h5, htKx, hux, hKx17, hxpos]
  exact ⟨b, b₂, r, {
    hm := hm
    hn := hn
    hx := hx
    hx100 := hx100
    ht := by rw [ht, hK]
    hr1 := hr1N
    hrx := hrx
    hkill1 := hkill1
    hkill2 := hkill2
    hbm := hbm
    hs := hs
    hF3 := hF3
    hthr := hthr
    hb₂ := hb₂
    ht9 := ht9 }⟩

/-- **The labelling property with density `2 n ^ (-9 / 10)`**, where `n = m + 1`, for every large
`m`. -/
theorem exists_labellingProperty_rpow :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, LabellingProperty (2 * ((m : ℝ) + 1) ^ (-(9 : ℝ) / 10)) m := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ,
      C = max (200000000000 * Real.exp 16) (Real.exp (20 * Real.exp 16)) := ⟨_, rfl⟩
  have hC1 : 200000000000 * Real.exp 16 ≤ C := by
    rw [hC]
    exact le_max_left _ _
  have hC2 : Real.exp (20 * Real.exp 16) ≤ C := by
    rw [hC]
    exact le_max_right _ _
  have hCpos : 0 < C := lt_of_lt_of_le (Real.exp_pos _) hC2
  refine ⟨⌈C ^ 10⌉₊ + 2, fun m hm => ?_⟩
  have hm2 : 2 ≤ m := by omega
  have hmC : C ^ 10 ≤ (m : ℝ) + 1 := by
    have h1 : (⌈C ^ 10⌉₊ : ℝ) ≤ m := by exact_mod_cast (by omega : ⌈C ^ 10⌉₊ ≤ m)
    have h2 := Nat.le_ceil (C ^ 10)
    linarith only [h1, h2]
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = ((m : ℝ) + 1) ^ ((1 : ℝ) / 10) := ⟨_, rfl⟩
  have hn0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hx10 : x ^ 10 = (m : ℝ) + 1 := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  have hCx : C ≤ x := by
    have h1 : (C ^ 10) ^ ((1 : ℝ) / 10) ≤ ((m : ℝ) + 1) ^ ((1 : ℝ) / 10) :=
      Real.rpow_le_rpow (by positivity) hmC (by norm_num)
    have h2 : (C ^ 10) ^ ((1 : ℝ) / 10) = C := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hCpos.le]
      norm_num
    rw [h2] at h1
    rw [hxdef]
    exact h1
  have hlog : 20 * Real.exp 16 ≤ Real.log x := by
    have h1 := Real.log_le_log (Real.exp_pos _) (hC2.trans hCx)
    rw [Real.log_exp] at h1
    exact h1
  obtain ⟨b, b₂, r, hM⟩ := exists_master m x hm2 hx10 hlog (hC1.trans hCx)
  obtain ⟨a₀, z₁, z₂, μ, κ, κ', κ₁, η₂, φ, σ, D, ε, p, xmax, hcond⟩ :=
    exists_numCond_of_master hM
  have hlab := labellingProperty_of_numCond hcond
  have hδ : 2 * x / ((m : ℝ) + 1) = 2 * ((m : ℝ) + 1) ^ (-(9 : ℝ) / 10) := by
    have h1 : ((m : ℝ) + 1) ^ (-(9 : ℝ) / 10) = ((m : ℝ) + 1) ^ ((1 : ℝ) / 10 - 1) := by
      congr 1
      norm_num
    rw [h1, Real.rpow_sub hn0, Real.rpow_one, hxdef]
    ring
  rw [hδ] at hlab
  exact hlab

/-- **Theorem R: a spanning hypercube under minimum degree `(1 - n ^ (-9 / 10)) * 2 ^ n`.**
There is `n₀` such that every graph on `2 ^ n` vertices with `n ≥ n₀` and minimum degree above
`(1 - n ^ (-9 / 10)) * 2 ^ n` contains `Qₙ`. **This is not the statement of Erdős 1035**, which
asks for a constant in place of `n ^ (-9 / 10)`. -/
theorem hypercube_isContained_of_rpow :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
      (∀ v, (G.degree v : ℝ) > (1 - (n : ℝ) ^ (-(9 : ℝ) / 10)) * 2 ^ n) →
        (SimpleGraph.hypercube n).IsContained G := by
  obtain ⟨m₀, hm₀⟩ := exists_labellingProperty_rpow
  refine ⟨m₀ + 1, fun n hn G _ hG => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : m₀ ≤ m := by omega
  refine hypercube_isContained_of_labelling (2 * ((m : ℝ) + 1) ^ (-(9 : ℝ) / 10)) m
    (hm₀ m hm) G (fun v => ?_)
  have h := hG v
  push_cast at h
  have e : 1 - 2 * ((m : ℝ) + 1) ^ (-(9 : ℝ) / 10) / 2 =
      1 - ((m : ℝ) + 1) ^ (-(9 : ℝ) / 10) := by ring
  rw [e]
  exact h

/-- The labelling property for the density `δ` gives it for every density `δ'` such that
`δ' * 2 ^ m` is below the next integer above `δ * 2 ^ m`: the number of pairs at a vertex is an
integer. -/
theorem labellingProperty_of_lt_floor_add_one {δ δ' : ℝ} {m : ℕ} (h : LabellingProperty δ m)
    (hδ : 0 ≤ δ) (hlt : δ' * 2 ^ m < (⌊δ * 2 ^ m⌋₊ : ℝ) + 1) : LabellingProperty δ' m := by
  have hfl : (⌊δ * 2 ^ m⌋₊ : ℝ) ≤ δ * 2 ^ m := Nat.floor_le (by positivity)
  have key : ∀ c : ℕ, (c : ℝ) ≤ δ' * 2 ^ m → (c : ℝ) ≤ δ * 2 ^ m := by
    intro c hc
    have h2 : (c : ℝ) < (⌊δ * 2 ^ m⌋₊ : ℝ) + 1 := lt_of_le_of_lt hc hlt
    have h3 : c < ⌊δ * 2 ^ m⌋₊ + 1 := by exact_mod_cast h2
    have h4 : (c : ℝ) ≤ (⌊δ * 2 ^ m⌋₊ : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 h3
    exact h4.trans hfl
  intro H hX hY
  exact h H (fun x => key _ (hX x)) (fun y => key _ (hY y))

/-- The reduction to the labelling property with minimum degree **at least**
`(1 - δ / 2) * 2 ^ (m + 1)`. -/
theorem hypercube_isContained_of_labelling_ge (δ : ℝ) (m : ℕ) (hδ : 0 ≤ δ)
    (hlab : LabellingProperty δ m) (G : SimpleGraph (Fin (2 ^ (m + 1)))) [DecidableRel G.Adj]
    (hG : ∀ v, (G.degree v : ℝ) ≥ (1 - δ / 2) * 2 ^ (m + 1)) :
    (SimpleGraph.hypercube (m + 1)).IsContained G := by
  have h2pos : (0 : ℝ) < 2 ^ m := by positivity
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊δ * 2 ^ m⌋₊ := ⟨_, rfl⟩
  have hk1 : δ * 2 ^ m < (k : ℝ) + 1 := by
    rw [hk]
    exact Nat.lt_floor_add_one _
  obtain ⟨δ', hδ'⟩ : ∃ δ' : ℝ, δ' = (δ * 2 ^ m + ((k : ℝ) + 1)) / 2 / 2 ^ m := ⟨_, rfl⟩
  have hδ'm : δ' * 2 ^ m = (δ * 2 ^ m + ((k : ℝ) + 1)) / 2 := by
    rw [hδ']
    field_simp
  have hlt : δ' * 2 ^ m < (⌊δ * 2 ^ m⌋₊ : ℝ) + 1 := by
    rw [hδ'm, ← hk]
    linarith
  have hgt : δ * 2 ^ m < δ' * 2 ^ m := by
    rw [hδ'm]
    linarith
  have hδδ' : δ < δ' := lt_of_mul_lt_mul_right hgt h2pos.le
  refine hypercube_isContained_of_labelling δ' m
    (labellingProperty_of_lt_floor_add_one hlab hδ hlt) G (fun v => ?_)
  have h := hG v
  have hpow : (0 : ℝ) < 2 ^ (m + 1) := by positivity
  have h5 : (1 - δ' / 2) * 2 ^ (m + 1) < (1 - δ / 2) * 2 ^ (m + 1) :=
    mul_lt_mul_of_pos_right (by linarith) hpow
  linarith

/-- **Theorem R as stated in `POLYNOMIAL_BOUND.md`:** there is `n₀` such that every graph on
`2 ^ n` vertices with `n ≥ n₀` and minimum degree at least `(1 - n ^ (-9 / 10)) * 2 ^ n` contains
`Qₙ`. **This is not the statement of Erdős 1035**, which asks for a constant in place of
`n ^ (-9 / 10)`. -/
theorem hypercube_isContained_of_rpow_ge :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
      (∀ v, (G.degree v : ℝ) ≥ (1 - (n : ℝ) ^ (-(9 : ℝ) / 10)) * 2 ^ n) →
        (SimpleGraph.hypercube n).IsContained G := by
  obtain ⟨m₀, hm₀⟩ := exists_labellingProperty_rpow
  refine ⟨m₀ + 1, fun n hn G _ hG => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : m₀ ≤ m := by omega
  refine hypercube_isContained_of_labelling_ge (2 * ((m : ℝ) + 1) ^ (-(9 : ℝ) / 10)) m
    (mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)) (hm₀ m hm) G (fun v => ?_)
  have h := hG v
  push_cast at h
  have e : 1 - 2 * ((m : ℝ) + 1) ^ (-(9 : ℝ) / 10) / 2 =
      1 - ((m : ℝ) + 1) ^ (-(9 : ℝ) / 10) := by ring
  rw [e]
  exact h

end Final

end Erdos1035Attempt

#print axioms Erdos1035Attempt.exists_master
#print axioms Erdos1035Attempt.exists_labellingProperty_rpow
#print axioms Erdos1035Attempt.hypercube_isContained_of_rpow
#print axioms Erdos1035Attempt.hypercube_isContained_of_rpow_ge
