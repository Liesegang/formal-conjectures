import FormalConjectures.ErdosProblems.«1035»

/-!
# Sampling: a dense set is witnessed by a short tuple (Claim 4 of `POLYNOMIAL_BOUND.md`)

**This file does not prove Erdős 1035 or Theorem R.** It proves the sampling argument in the
proof of Claim 4 of the human-style proof of Theorem R (`POLYNOMIAL_BOUND.md`).

A bipartite graph between `X` and `Y` is given by the neighbourhoods `B y : Finset X` of the
vertices `y : Y`. For a tuple `τ : Fin a₀ → X`, `hits (B y) τ` is the number of entries of `τ`
that lie in `B y`.

## Main results

* `sum_exp_hits`: the moment generating function of the number of hits of a tuple that is
  uniform on the tuples with entries in `𝒜`.
* `card_hits_ge_le` and `card_hits_le_le`: the two Chernoff bounds that follow from it.
* `exists_sample_tuple`: if `|T| exp (-η a₀ / 24) < 1`, there is a tuple `τ` with entries in `𝒜`
  such that, for every `y ∈ T`, many hits (at least `η a₀ / 4`) are forced when `y` is adjacent
  to at least the proportion `η / 2` of `𝒜`, and many hits force that `y` is adjacent to at
  least the proportion `η / 8` of `𝒜`.
* `exists_sample_dense`: the deduction of Claim 4. If every vertex of `𝒜` is adjacent to more
  than the proportion `η` of `C ⊆ T`, then for some tuple `τ` the set `C₀` of the vertices of
  `T` with many hits has more than `(η / 2) |C|` elements, and at least `(η / 16) |𝒜|` vertices
  of `𝒜` are adjacent to more than the proportion `η / 16` of `C₀`.
-/

namespace Erdos1035Attempt

open Finset

section Sampling

variable {X : Type*} [DecidableEq X]

/-- The number of entries of the tuple `τ` that lie in `B`. -/
def hits (B : Finset X) {a₀ : ℕ} (τ : Fin a₀ → X) : ℕ :=
  (univ.filter (fun i => τ i ∈ B)).card

/-- The moment generating function of the number of hits. -/
theorem sum_exp_hits (𝒜 B : Finset X) (a₀ : ℕ) (lam : ℝ) :
    ∑ τ ∈ Fintype.piFinset (fun _ : Fin a₀ => 𝒜), Real.exp (lam * (hits B τ : ℝ)) =
      (((𝒜 \ B).card : ℝ) + Real.exp lam * (𝒜 ∩ B).card) ^ a₀ := by
  have h1 : ∀ τ : Fin a₀ → X, Real.exp (lam * (hits B τ : ℝ)) =
      ∏ i, (if τ i ∈ B then Real.exp lam else 1) := by
    intro τ
    have h2 : (hits B τ : ℝ) = ∑ i : Fin a₀, if τ i ∈ B then (1 : ℝ) else 0 := by
      rw [hits, Finset.sum_boole]
    rw [h2, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs
    · rw [mul_one]
    · rw [mul_zero, Real.exp_zero]
  rw [Finset.sum_congr rfl (fun τ _ => h1 τ),
    ← Finset.prod_univ_sum (fun _ : Fin a₀ => 𝒜) (fun _ x => if x ∈ B then Real.exp lam else 1),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
    Finset.filter_mem_eq_inter, Finset.filter_notMem_eq_sdiff]
  ring

/-- **Chernoff, upper tail.** If `B` has at most the proportion `p` of `𝒜`, then a tuple has at
least `r` hits with probability at most `exp (p a₀ - r log 2)`. -/
theorem card_hits_ge_le (𝒜 B : Finset X) (a₀ : ℕ) (p r : ℝ)
    (hp : ((𝒜 ∩ B).card : ℝ) ≤ p * 𝒜.card) :
    (((Fintype.piFinset (fun _ : Fin a₀ => 𝒜)).filter
        (fun τ => r ≤ (hits B τ : ℝ))).card : ℝ) ≤
      Real.exp (p * a₀ - Real.log 2 * r) * (𝒜.card : ℝ) ^ a₀ := by
  have hmgf := sum_exp_hits 𝒜 B a₀ (Real.log 2)
  rw [Real.exp_log two_pos] at hmgf
  have hsplit : ((𝒜 \ B).card : ℝ) + (𝒜 ∩ B).card = 𝒜.card := by
    exact_mod_cast Finset.card_sdiff_add_card_inter 𝒜 B
  have ha0 : (0 : ℝ) ≤ 𝒜.card := Nat.cast_nonneg _
  have hbase : ((𝒜 \ B).card : ℝ) + 2 * (𝒜 ∩ B).card ≤ 𝒜.card * Real.exp p := by
    have h1 : (1 : ℝ) + p ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
    nlinarith [mul_le_mul_of_nonneg_left h1 ha0]
  have hbase0 : (0 : ℝ) ≤ ((𝒜 \ B).card : ℝ) + 2 * (𝒜 ∩ B).card := by positivity
  have hpow : (((𝒜 \ B).card : ℝ) + 2 * (𝒜 ∩ B).card) ^ a₀ ≤
      (𝒜.card : ℝ) ^ a₀ * Real.exp (p * a₀) := by
    calc (((𝒜 \ B).card : ℝ) + 2 * (𝒜 ∩ B).card) ^ a₀
        ≤ (𝒜.card * Real.exp p) ^ a₀ := pow_le_pow_left₀ hbase0 hbase a₀
      _ = (𝒜.card : ℝ) ^ a₀ * Real.exp (p * a₀) := by
          rw [mul_pow, ← Real.exp_nat_mul, mul_comm (a₀ : ℝ) p]
  have hmarkov : (((Fintype.piFinset (fun _ : Fin a₀ => 𝒜)).filter
      (fun τ => r ≤ (hits B τ : ℝ))).card : ℝ) * Real.exp (Real.log 2 * r) ≤
      ∑ τ ∈ Fintype.piFinset (fun _ : Fin a₀ => 𝒜),
        Real.exp (Real.log 2 * (hits B τ : ℝ)) := by
    calc (((Fintype.piFinset (fun _ : Fin a₀ => 𝒜)).filter
          (fun τ => r ≤ (hits B τ : ℝ))).card : ℝ) * Real.exp (Real.log 2 * r)
        = ∑ _τ ∈ (Fintype.piFinset (fun _ : Fin a₀ => 𝒜)).filter
            (fun τ => r ≤ (hits B τ : ℝ)), Real.exp (Real.log 2 * r) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ τ ∈ (Fintype.piFinset (fun _ : Fin a₀ => 𝒜)).filter
            (fun τ => r ≤ (hits B τ : ℝ)), Real.exp (Real.log 2 * (hits B τ : ℝ)) :=
          Finset.sum_le_sum fun τ hτ => Real.exp_le_exp.2
            (mul_le_mul_of_nonneg_left (Finset.mem_filter.1 hτ).2 (Real.log_nonneg one_le_two))
      _ ≤ ∑ τ ∈ Fintype.piFinset (fun _ : Fin a₀ => 𝒜),
            Real.exp (Real.log 2 * (hits B τ : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => (Real.exp_pos _).le
  have hexp : Real.exp (p * a₀ - Real.log 2 * r) * Real.exp (Real.log 2 * r) =
      Real.exp (p * a₀) := by
    rw [← Real.exp_add]
    congr 1
    ring
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos (Real.log 2 * r))
  calc (((Fintype.piFinset (fun _ : Fin a₀ => 𝒜)).filter
        (fun τ => r ≤ (hits B τ : ℝ))).card : ℝ) * Real.exp (Real.log 2 * r)
      ≤ (𝒜.card : ℝ) ^ a₀ * Real.exp (p * a₀) := hmarkov.trans (hmgf.le.trans hpow)
    _ = Real.exp (p * a₀ - Real.log 2 * r) * (𝒜.card : ℝ) ^ a₀ *
          Real.exp (Real.log 2 * r) := by
        rw [← hexp]
        ring

/-- **Chernoff, lower tail.** If `B` has at least the proportion `p` of `𝒜`, then a tuple has at
most `r` hits with probability at most `exp (r log 2 - p a₀ / 2)`. -/
theorem card_hits_le_le (𝒜 B : Finset X) (a₀ : ℕ) (p r : ℝ)
    (hp : p * 𝒜.card ≤ ((𝒜 ∩ B).card : ℝ)) :
    (((Fintype.piFinset (fun _ : Fin a₀ => 𝒜)).filter
        (fun τ => (hits B τ : ℝ) ≤ r)).card : ℝ) ≤
      Real.exp (Real.log 2 * r - p * a₀ / 2) * (𝒜.card : ℝ) ^ a₀ := by
  have hmgf := sum_exp_hits 𝒜 B a₀ (-Real.log 2)
  rw [Real.exp_neg, Real.exp_log two_pos] at hmgf
  have hsplit : ((𝒜 \ B).card : ℝ) + (𝒜 ∩ B).card = 𝒜.card := by
    exact_mod_cast Finset.card_sdiff_add_card_inter 𝒜 B
  have ha0 : (0 : ℝ) ≤ 𝒜.card := Nat.cast_nonneg _
  have hbase : ((𝒜 \ B).card : ℝ) + 2⁻¹ * (𝒜 ∩ B).card ≤ 𝒜.card * Real.exp (-(p / 2)) := by
    have h1 : (1 : ℝ) - p / 2 ≤ Real.exp (-(p / 2)) := by
      linarith [Real.add_one_le_exp (-(p / 2))]
    nlinarith [mul_le_mul_of_nonneg_left h1 ha0]
  have hbase0 : (0 : ℝ) ≤ ((𝒜 \ B).card : ℝ) + 2⁻¹ * (𝒜 ∩ B).card := by positivity
  have hpow : (((𝒜 \ B).card : ℝ) + 2⁻¹ * (𝒜 ∩ B).card) ^ a₀ ≤
      (𝒜.card : ℝ) ^ a₀ * Real.exp (-(p * a₀ / 2)) := by
    calc (((𝒜 \ B).card : ℝ) + 2⁻¹ * (𝒜 ∩ B).card) ^ a₀
        ≤ (𝒜.card * Real.exp (-(p / 2))) ^ a₀ := pow_le_pow_left₀ hbase0 hbase a₀
      _ = (𝒜.card : ℝ) ^ a₀ * Real.exp (-(p * a₀ / 2)) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
          ring
  have hmarkov : (((Fintype.piFinset (fun _ : Fin a₀ => 𝒜)).filter
      (fun τ => (hits B τ : ℝ) ≤ r)).card : ℝ) * Real.exp (-Real.log 2 * r) ≤
      ∑ τ ∈ Fintype.piFinset (fun _ : Fin a₀ => 𝒜),
        Real.exp (-Real.log 2 * (hits B τ : ℝ)) := by
    calc (((Fintype.piFinset (fun _ : Fin a₀ => 𝒜)).filter
          (fun τ => (hits B τ : ℝ) ≤ r)).card : ℝ) * Real.exp (-Real.log 2 * r)
        = ∑ _τ ∈ (Fintype.piFinset (fun _ : Fin a₀ => 𝒜)).filter
            (fun τ => (hits B τ : ℝ) ≤ r), Real.exp (-Real.log 2 * r) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ τ ∈ (Fintype.piFinset (fun _ : Fin a₀ => 𝒜)).filter
            (fun τ => (hits B τ : ℝ) ≤ r), Real.exp (-Real.log 2 * (hits B τ : ℝ)) := by
          refine Finset.sum_le_sum fun τ hτ => Real.exp_le_exp.2 ?_
          have h1 := (Finset.mem_filter.1 hτ).2
          have h2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg one_le_two
          nlinarith
      _ ≤ ∑ τ ∈ Fintype.piFinset (fun _ : Fin a₀ => 𝒜),
            Real.exp (-Real.log 2 * (hits B τ : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => (Real.exp_pos _).le
  have hexp : Real.exp (Real.log 2 * r - p * a₀ / 2) * Real.exp (-Real.log 2 * r) =
      Real.exp (-(p * a₀ / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos (-Real.log 2 * r))
  calc (((Fintype.piFinset (fun _ : Fin a₀ => 𝒜)).filter
        (fun τ => (hits B τ : ℝ) ≤ r)).card : ℝ) * Real.exp (-Real.log 2 * r)
      ≤ (𝒜.card : ℝ) ^ a₀ * Real.exp (-(p * a₀ / 2)) := hmarkov.trans (hmgf.le.trans hpow)
    _ = Real.exp (Real.log 2 * r - p * a₀ / 2) * (𝒜.card : ℝ) ^ a₀ *
          Real.exp (-Real.log 2 * r) := by
        rw [← hexp]
        ring

variable {Y : Type*}

/-- **A sample tuple.** There is a tuple `τ` with entries in `𝒜` such that for every `y ∈ T`:
if `B y` has at least the proportion `η / 2` of `𝒜`, then `τ` has at least `η a₀ / 4` hits in
`B y`; and if `τ` has at least `η a₀ / 4` hits in `B y`, then `B y` has at least the proportion
`η / 8` of `𝒜`. -/
theorem exists_sample_tuple (𝒜 : Finset X) (hne : 𝒜.Nonempty) (T : Finset Y)
    (B : Y → Finset X) (η : ℝ) (hη : 0 < η) (a₀ : ℕ)
    (hsum : (T.card : ℝ) * Real.exp (-(η * a₀) / 24) < 1) :
    ∃ τ : Fin a₀ → X, (∀ i, τ i ∈ 𝒜) ∧ ∀ y ∈ T,
      (η / 2 * 𝒜.card ≤ ((𝒜 ∩ B y).card : ℝ) → η / 4 * a₀ ≤ (hits (B y) τ : ℝ)) ∧
      (η / 4 * a₀ ≤ (hits (B y) τ : ℝ) → η / 8 * 𝒜.card ≤ ((𝒜 ∩ B y).card : ℝ)) := by
  classical
  have hapos : (0 : ℝ) < 𝒜.card := by exact_mod_cast hne.card_pos
  have hΩcard : ((Fintype.piFinset (fun _ : Fin a₀ => 𝒜)).card : ℝ) = (𝒜.card : ℝ) ^ a₀ := by
    rw [Fintype.card_piFinset_const]
    push_cast
    rfl
  have hΩpos : (0 : ℝ) < (𝒜.card : ℝ) ^ a₀ := pow_pos hapos a₀
  have hηa : (0 : ℝ) ≤ η * a₀ := by positivity
  have hlog1 := Real.log_two_lt_d9
  have hlog2 := Real.log_two_gt_d9
  -- the bad tuples of one vertex are few
  have hbad : ∀ y ∈ T, (((Fintype.piFinset (fun _ : Fin a₀ => 𝒜)).filter (fun τ =>
      ¬((η / 2 * 𝒜.card ≤ ((𝒜 ∩ B y).card : ℝ) → η / 4 * a₀ ≤ (hits (B y) τ : ℝ)) ∧
        (η / 4 * a₀ ≤ (hits (B y) τ : ℝ) → η / 8 * 𝒜.card ≤ ((𝒜 ∩ B y).card : ℝ))))).card :
      ℝ) ≤ Real.exp (-(η * a₀) / 24) * (𝒜.card : ℝ) ^ a₀ := by
    intro y _
    by_cases h1 : η / 2 * 𝒜.card ≤ ((𝒜 ∩ B y).card : ℝ)
    · -- many neighbours: a bad tuple has few hits
      have hsub : (Fintype.piFinset (fun _ : Fin a₀ => 𝒜)).filter (fun τ =>
          ¬((η / 2 * 𝒜.card ≤ ((𝒜 ∩ B y).card : ℝ) → η / 4 * a₀ ≤ (hits (B y) τ : ℝ)) ∧
            (η / 4 * a₀ ≤ (hits (B y) τ : ℝ) → η / 8 * 𝒜.card ≤ ((𝒜 ∩ B y).card : ℝ)))) ⊆
          (Fintype.piFinset (fun _ : Fin a₀ => 𝒜)).filter
            (fun τ => (hits (B y) τ : ℝ) ≤ η / 4 * a₀) := by
        intro τ hτ
        rw [Finset.mem_filter] at hτ ⊢
        refine ⟨hτ.1, ?_⟩
        by_contra hcon
        rw [not_le] at hcon
        refine hτ.2 ⟨fun _ => hcon.le, fun _ => ?_⟩
        nlinarith
      have h2 := card_hits_le_le 𝒜 (B y) a₀ (η / 2) (η / 4 * a₀) h1
      have h3 : Real.exp (Real.log 2 * (η / 4 * a₀) - η / 2 * a₀ / 2) ≤
          Real.exp (-(η * a₀) / 24) := Real.exp_le_exp.2 (by nlinarith)
      calc _ ≤ (((Fintype.piFinset (fun _ : Fin a₀ => 𝒜)).filter
              (fun τ => (hits (B y) τ : ℝ) ≤ η / 4 * a₀)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ Real.exp (Real.log 2 * (η / 4 * a₀) - η / 2 * a₀ / 2) * (𝒜.card : ℝ) ^ a₀ := h2
        _ ≤ Real.exp (-(η * a₀) / 24) * (𝒜.card : ℝ) ^ a₀ :=
            mul_le_mul_of_nonneg_right h3 hΩpos.le
    · by_cases h2 : η / 8 * 𝒜.card ≤ ((𝒜 ∩ B y).card : ℝ)
      · -- no bad tuples
        have hempty : (Fintype.piFinset (fun _ : Fin a₀ => 𝒜)).filter (fun τ =>
            ¬((η / 2 * 𝒜.card ≤ ((𝒜 ∩ B y).card : ℝ) → η / 4 * a₀ ≤ (hits (B y) τ : ℝ)) ∧
              (η / 4 * a₀ ≤ (hits (B y) τ : ℝ) → η / 8 * 𝒜.card ≤ ((𝒜 ∩ B y).card : ℝ)))) =
            ∅ :=
          Finset.filter_eq_empty_iff.2 fun τ _ hτ => hτ ⟨fun h => absurd h h1, fun _ => h2⟩
        rw [hempty]
        simp only [Finset.card_empty, Nat.cast_zero]
        positivity
      · -- few neighbours: a bad tuple has many hits
        rw [not_le] at h2
        have hsub : (Fintype.piFinset (fun _ : Fin a₀ => 𝒜)).filter (fun τ =>
            ¬((η / 2 * 𝒜.card ≤ ((𝒜 ∩ B y).card : ℝ) → η / 4 * a₀ ≤ (hits (B y) τ : ℝ)) ∧
              (η / 4 * a₀ ≤ (hits (B y) τ : ℝ) → η / 8 * 𝒜.card ≤ ((𝒜 ∩ B y).card : ℝ)))) ⊆
            (Fintype.piFinset (fun _ : Fin a₀ => 𝒜)).filter
              (fun τ => η / 4 * a₀ ≤ (hits (B y) τ : ℝ)) := by
          intro τ hτ
          rw [Finset.mem_filter] at hτ ⊢
          refine ⟨hτ.1, ?_⟩
          by_contra hcon
          exact hτ.2 ⟨fun h => absurd h h1, fun h => absurd h hcon⟩
        have h3 := card_hits_ge_le 𝒜 (B y) a₀ (η / 8) (η / 4 * a₀) h2.le
        have h4 : Real.exp (η / 8 * a₀ - Real.log 2 * (η / 4 * a₀)) ≤
            Real.exp (-(η * a₀) / 24) := Real.exp_le_exp.2 (by nlinarith)
        calc _ ≤ (((Fintype.piFinset (fun _ : Fin a₀ => 𝒜)).filter
                (fun τ => η / 4 * a₀ ≤ (hits (B y) τ : ℝ))).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
          _ ≤ Real.exp (η / 8 * a₀ - Real.log 2 * (η / 4 * a₀)) * (𝒜.card : ℝ) ^ a₀ := h3
          _ ≤ Real.exp (-(η * a₀) / 24) * (𝒜.card : ℝ) ^ a₀ :=
              mul_le_mul_of_nonneg_right h4 hΩpos.le
  -- some tuple is good for all vertices
  by_contra hcon
  have hcon' : ∀ τ : Fin a₀ → X, (∀ i, τ i ∈ 𝒜) → ∃ y ∈ T,
      ¬((η / 2 * 𝒜.card ≤ ((𝒜 ∩ B y).card : ℝ) → η / 4 * a₀ ≤ (hits (B y) τ : ℝ)) ∧
        (η / 4 * a₀ ≤ (hits (B y) τ : ℝ) → η / 8 * 𝒜.card ≤ ((𝒜 ∩ B y).card : ℝ))) := by
    intro τ hτ
    by_contra h
    refine hcon ⟨τ, hτ, fun y hy => ?_⟩
    by_contra h2
    exact h ⟨y, hy, h2⟩
  have hcover : Fintype.piFinset (fun _ : Fin a₀ => 𝒜) ⊆ T.biUnion (fun y =>
      (Fintype.piFinset (fun _ : Fin a₀ => 𝒜)).filter (fun τ =>
        ¬((η / 2 * 𝒜.card ≤ ((𝒜 ∩ B y).card : ℝ) → η / 4 * a₀ ≤ (hits (B y) τ : ℝ)) ∧
          (η / 4 * a₀ ≤ (hits (B y) τ : ℝ) → η / 8 * 𝒜.card ≤ ((𝒜 ∩ B y).card : ℝ))))) := by
    intro τ hτ
    obtain ⟨y, hy, hbady⟩ := hcon' τ (Fintype.mem_piFinset.1 hτ)
    exact Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_filter.2 ⟨hτ, hbady⟩⟩
  have h1 := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have h2 : ((Fintype.piFinset (fun _ : Fin a₀ => 𝒜)).card : ℝ) ≤
      ∑ y ∈ T, (((Fintype.piFinset (fun _ : Fin a₀ => 𝒜)).filter (fun τ =>
        ¬((η / 2 * 𝒜.card ≤ ((𝒜 ∩ B y).card : ℝ) → η / 4 * a₀ ≤ (hits (B y) τ : ℝ)) ∧
          (η / 4 * a₀ ≤ (hits (B y) τ : ℝ) → η / 8 * 𝒜.card ≤ ((𝒜 ∩ B y).card : ℝ))))).card :
        ℝ) := by
    exact_mod_cast h1
  have h3 := h2.trans (Finset.sum_le_sum hbad)
  rw [Finset.sum_const, nsmul_eq_mul, hΩcard] at h3
  nlinarith [mul_pos (sub_pos.2 hsum) hΩpos]

/-- Counting the pairs between `𝒜` and `S` from both sides. -/
theorem sum_card_filter_mem (𝒜 : Finset X) (S : Finset Y) (B : Y → Finset X) :
    ∑ x ∈ 𝒜, (S.filter (fun y => x ∈ B y)).card = ∑ y ∈ S, (𝒜 ∩ B y).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter]

/-- **The deduction of Claim 4.** If every vertex of `𝒜` is adjacent to more than the proportion
`η` of `C ⊆ T`, then for some tuple `τ` with entries in `𝒜` the set `C₀` of the vertices of `T`
with at least `η a₀ / 4` hits has more than `(η / 2) |C|` elements, and at least `(η / 16) |𝒜|`
vertices of `𝒜` are adjacent to more than the proportion `η / 16` of `C₀`. -/
theorem exists_sample_dense [DecidableEq Y] (𝒜 : Finset X) (hne : 𝒜.Nonempty) (T C : Finset Y)
    (hCT : C ⊆ T) (B : Y → Finset X) (η : ℝ) (hη : 0 < η) (a₀ : ℕ)
    (hsum : (T.card : ℝ) * Real.exp (-(η * a₀) / 24) < 1)
    (hdense : ∀ x ∈ 𝒜, η * C.card < ((C.filter (fun y => x ∈ B y)).card : ℝ)) :
    ∃ τ : Fin a₀ → X, (∀ i, τ i ∈ 𝒜) ∧
      η / 2 * C.card <
        ((T.filter (fun y => η / 4 * a₀ ≤ (hits (B y) τ : ℝ))).card : ℝ) ∧
      η / 16 * 𝒜.card ≤ ((𝒜.filter (fun x =>
        η / 16 * ((T.filter (fun y => η / 4 * a₀ ≤ (hits (B y) τ : ℝ))).card : ℝ) <
          (((T.filter (fun y => η / 4 * a₀ ≤ (hits (B y) τ : ℝ))).filter
            (fun y => x ∈ B y)).card : ℝ))).card : ℝ) := by
  classical
  obtain ⟨τ, hτ𝒜, hτ⟩ := exists_sample_tuple 𝒜 hne T B η hη a₀ hsum
  refine ⟨τ, hτ𝒜, ?_⟩
  have hapos : (0 : ℝ) < 𝒜.card := by exact_mod_cast hne.card_pos
  generalize hC₀ : T.filter (fun y => η / 4 * a₀ ≤ (hits (B y) τ : ℝ)) = C₀
  have hC₀mem : ∀ y, y ∈ C₀ ↔ y ∈ T ∧ η / 4 * a₀ ≤ (hits (B y) τ : ℝ) := by
    intro y
    rw [← hC₀, Finset.mem_filter]
  -- the vertices of `C` with many neighbours in `𝒜`
  have hCm_sub : C.filter (fun y => η / 2 * 𝒜.card ≤ ((𝒜 ∩ B y).card : ℝ)) ⊆ C₀ := by
    intro y hy
    rw [Finset.mem_filter] at hy
    exact (hC₀mem y).2 ⟨hCT hy.1, (hτ y (hCT hy.1)).1 hy.2⟩
  have hedgeC : ∑ x ∈ 𝒜, ((C.filter (fun y => x ∈ B y)).card : ℝ) =
      ∑ y ∈ C, ((𝒜 ∩ B y).card : ℝ) := by
    exact_mod_cast sum_card_filter_mem 𝒜 C B
  have hlow : η * C.card * 𝒜.card < ∑ x ∈ 𝒜, ((C.filter (fun y => x ∈ B y)).card : ℝ) := by
    calc η * C.card * 𝒜.card = ∑ _x ∈ 𝒜, η * (C.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ < ∑ x ∈ 𝒜, ((C.filter (fun y => x ∈ B y)).card : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hne hdense
  have hup : ∑ y ∈ C, ((𝒜 ∩ B y).card : ℝ) ≤
      ((C.filter (fun y => η / 2 * 𝒜.card ≤ ((𝒜 ∩ B y).card : ℝ))).card : ℝ) * 𝒜.card +
        C.card * (η / 2 * 𝒜.card) := by
    have hterm : ∀ y ∈ C, ((𝒜 ∩ B y).card : ℝ) ≤
        (if η / 2 * 𝒜.card ≤ ((𝒜 ∩ B y).card : ℝ) then (𝒜.card : ℝ) else 0) +
          η / 2 * 𝒜.card := by
      intro y _
      have h1 : ((𝒜 ∩ B y).card : ℝ) ≤ 𝒜.card := by
        exact_mod_cast Finset.card_le_card Finset.inter_subset_left
      split_ifs with h
      · have : (0 : ℝ) ≤ η / 2 * 𝒜.card := by positivity
        linarith
      · rw [not_le] at h
        linarith
    calc ∑ y ∈ C, ((𝒜 ∩ B y).card : ℝ)
        ≤ ∑ y ∈ C, ((if η / 2 * 𝒜.card ≤ ((𝒜 ∩ B y).card : ℝ) then (𝒜.card : ℝ) else 0) +
            η / 2 * 𝒜.card) := Finset.sum_le_sum hterm
      _ = ((C.filter (fun y => η / 2 * 𝒜.card ≤ ((𝒜 ∩ B y).card : ℝ))).card : ℝ) * 𝒜.card +
            C.card * (η / 2 * 𝒜.card) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
            nsmul_eq_mul, nsmul_eq_mul]
  have hCm : η / 2 * C.card <
      ((C.filter (fun y => η / 2 * 𝒜.card ≤ ((𝒜 ∩ B y).card : ℝ))).card : ℝ) := by
    rw [hedgeC] at hlow
    have h1 : η / 2 * C.card * 𝒜.card <
        ((C.filter (fun y => η / 2 * 𝒜.card ≤ ((𝒜 ∩ B y).card : ℝ))).card : ℝ) * 𝒜.card := by
      nlinarith
    exact lt_of_mul_lt_mul_right h1 hapos.le
  have hC₀big : η / 2 * C.card < (C₀.card : ℝ) :=
    lt_of_lt_of_le hCm (by exact_mod_cast Finset.card_le_card hCm_sub)
  have hC₀pos : (0 : ℝ) < C₀.card := lt_of_le_of_lt (by positivity) hC₀big
  refine ⟨hC₀big, ?_⟩
  -- edges between `𝒜` and `C₀`
  have hedge : ∑ x ∈ 𝒜, ((C₀.filter (fun y => x ∈ B y)).card : ℝ) =
      ∑ y ∈ C₀, ((𝒜 ∩ B y).card : ℝ) := by
    exact_mod_cast sum_card_filter_mem 𝒜 C₀ B
  have hlow₀ : η / 8 * 𝒜.card * C₀.card ≤ ∑ y ∈ C₀, ((𝒜 ∩ B y).card : ℝ) := by
    calc η / 8 * 𝒜.card * C₀.card = ∑ _y ∈ C₀, η / 8 * (𝒜.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ y ∈ C₀, ((𝒜 ∩ B y).card : ℝ) :=
          Finset.sum_le_sum fun y hy =>
            (hτ y ((hC₀mem y).1 hy).1).2 ((hC₀mem y).1 hy).2
  have hup₀ : ∑ x ∈ 𝒜, ((C₀.filter (fun y => x ∈ B y)).card : ℝ) ≤
      ((𝒜.filter (fun x => η / 16 * (C₀.card : ℝ) <
        ((C₀.filter (fun y => x ∈ B y)).card : ℝ))).card : ℝ) * C₀.card +
        𝒜.card * (η / 16 * C₀.card) := by
    have hterm : ∀ x ∈ 𝒜, ((C₀.filter (fun y => x ∈ B y)).card : ℝ) ≤
        (if η / 16 * (C₀.card : ℝ) < ((C₀.filter (fun y => x ∈ B y)).card : ℝ) then
          (C₀.card : ℝ) else 0) + η / 16 * C₀.card := by
      intro x _
      have h1 : ((C₀.filter (fun y => x ∈ B y)).card : ℝ) ≤ C₀.card := by
        exact_mod_cast Finset.card_filter_le _ _
      split_ifs with h
      · have : (0 : ℝ) ≤ η / 16 * C₀.card := by positivity
        linarith
      · rw [not_lt] at h
        linarith
    calc ∑ x ∈ 𝒜, ((C₀.filter (fun y => x ∈ B y)).card : ℝ)
        ≤ ∑ x ∈ 𝒜, ((if η / 16 * (C₀.card : ℝ) < ((C₀.filter (fun y => x ∈ B y)).card : ℝ)
            then (C₀.card : ℝ) else 0) + η / 16 * C₀.card) := Finset.sum_le_sum hterm
      _ = ((𝒜.filter (fun x => η / 16 * (C₀.card : ℝ) <
            ((C₀.filter (fun y => x ∈ B y)).card : ℝ))).card : ℝ) * C₀.card +
            𝒜.card * (η / 16 * C₀.card) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
            nsmul_eq_mul, nsmul_eq_mul]
  rw [hedge] at hup₀
  have hfin : η / 16 * 𝒜.card * C₀.card ≤
      ((𝒜.filter (fun x => η / 16 * (C₀.card : ℝ) <
        ((C₀.filter (fun y => x ∈ B y)).card : ℝ))).card : ℝ) * C₀.card := by
    nlinarith
  exact le_of_mul_le_mul_right hfin hC₀pos

end Sampling

end Erdos1035Attempt

#print axioms Erdos1035Attempt.sum_exp_hits
#print axioms Erdos1035Attempt.card_hits_ge_le
#print axioms Erdos1035Attempt.card_hits_le_le
#print axioms Erdos1035Attempt.exists_sample_tuple
#print axioms Erdos1035Attempt.exists_sample_dense
