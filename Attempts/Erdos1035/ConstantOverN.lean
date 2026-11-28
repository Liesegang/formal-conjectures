import FormalConjectures.ErdosProblems.«1035»

/-!
# A spanning hypercube under minimum degree `(1 - log n / (3840 n)) * 2 ^ n`

The Formal Conjectures statement `Erdos1035.erdos_1035` asks for a constant `c > 0` such that
every graph on `2 ^ n` vertices with minimum degree above `(1 - c) * 2 ^ n` contains `Qₙ`.
**This file does not prove that statement.** It proves two weaker ones:

* `Erdos1035Attempt.hypercube_isContained_of_log_div_dim`: there is `n₀` such that every graph
  on `2 ^ n` vertices with `n ≥ n₀` and minimum degree above
  `(1 - log n / (3840 * n)) * 2 ^ n` contains `Qₙ` (natural logarithm).
* `Erdos1035Attempt.hypercube_isContained_of_const_div_dim`: for every constant `C` there is
  `n₀` such that every graph on `2 ^ n` vertices with `n ≥ n₀` and minimum degree above
  `(1 - C / n) * 2 ^ n` contains `Qₙ`.

The Sauer–Spencer theorem (`Main.lean`) gives `1 / (2 * n)` in place of `log n / (3840 * n)`,
for all `n`. Both `log n / (3840 * n)` and `C / n` tend to `0`, so this is far from a
constant `c`.

The proof follows the plan of `LOG_IMPROVEMENT.md` (Theorem L), rearranged for formalization.

1. Reduction (copied from `Main.lean`): it suffices to label the cube twice, by `f` and `g`,
   so that `(f a, g a')` avoids a bipartite graph `H` of small degree whenever `a` and `a'`
   differ in at most one coordinate (`hypercube_isContained_of_labelling`).
2. Tools, in counting form for the uniform measure on a finite product space `ι → α`:
   McDiarmid's bounded differences inequality (`card_ge_le_of_bounded_differences`,
   `card_le_le_of_bounded_differences`) and the symmetric local lemma with its lower bound
   (`card_avoid_ge_of_local_lemma`).
3. Blocks and placement: the blocks are the cosets of a code of minimum distance 3, so the
   points of a closed neighbourhood lie in distinct blocks (`rep_injOn_nbhd`). The placement
   `place` is a base labelling composed with independent translations of the blocks; the
   labels of a closed neighbourhood are independent (`card_avoid_nbhd`).
4. A regular base labelling exists (`exists_regular_labelling`).
5. Three good events: every place has many candidates (`card_few_cand_le`, and
   `card_all_many_cand_ge` by the local lemma), every vertex has many places
   (`card_few_places_le`), and the second moment is small (`avg_secondMoment_le`,
   `card_large_secondMoment_le`).
6. Assembly (`exists_labelling_of_numeric`) with the second-moment form of Hall's condition
   (`exists_matching_of_second_moment`, copied from `Hall.lean`), the numerical conditions in
   large dimension (`exists_labelling_of_conditions`), and the two choices of the density:
   `L / m` with `L` constant (`exists_labelling_of_large`) and `log m / (960 * m)`
   (`exists_labelling_of_log`), each followed by the statement for graphs.
-/

namespace Erdos1035Attempt

section Reduction

open SimpleGraph

/- ### Reduction to a labelling statement -/

/-- The number of ones of a bit vector. -/
def wt {n : ℕ} (v : Fin n → Bool) : ℕ := ∑ i, (v i).toNat

/-- `|u| + |v| = #{i | u i ≠ v i} + 2 * |u ∧ v|`. -/
lemma wt_add_wt {n : ℕ} (u v : Fin n → Bool) :
    wt u + wt v =
      (Finset.univ.filter (fun i => u i ≠ v i)).card + 2 * wt (fun i => u i && v i) := by
  unfold wt
  rw [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  cases hu : u i <;> cases hv : v i <;> simp [hu, hv]

/-- Dropping the last coordinate. -/
def initBits {m : ℕ} (v : Fin (m + 1) → Bool) : Fin m → Bool := fun i => v (Fin.castSucc i)

lemma wt_eq_initBits {m : ℕ} (v : Fin (m + 1) → Bool) :
    wt v = wt (initBits v) + (v (Fin.last m)).toNat := by
  unfold wt initBits
  rw [Fin.sum_univ_castSucc]

/-- A bit vector is determined by its first coordinates and the parity of its weight. -/
lemma eq_of_initBits_eq {m : ℕ} {v w : Fin (m + 1) → Bool} (h : initBits v = initBits w)
    (hp : wt v % 2 = wt w % 2) : v = w := by
  have hl : v (Fin.last m) = w (Fin.last m) := by
    rw [wt_eq_initBits v, wt_eq_initBits w, h] at hp
    cases hv : v (Fin.last m) <;> cases hw : w (Fin.last m) <;> rw [hv, hw] at hp <;>
      first
        | rfl
        | (exfalso; simp only [Bool.toNat_false, Bool.toNat_true] at hp; omega)
  funext i
  refine Fin.lastCases hl (fun j => ?_) i
  exact congrFun h j

lemma initBits_dist_le {m : ℕ} (v w : Fin (m + 1) → Bool) :
    (Finset.univ.filter (fun j => initBits v j ≠ initBits w j)).card ≤
      (Finset.univ.filter (fun i => v i ≠ w i)).card := by
  apply Finset.card_le_card_of_injOn (fun j => Fin.castSucc j)
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ _, hj.2⟩
  · intro a _ b _ hab
    exact Fin.castSucc_injective _ hab

/-- A vertex, its neighbours and its non-neighbours are all the vertices. -/
lemma card_nonadj_add_degree_le {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (v : Fin N) :
    (Finset.univ.filter (fun w => ¬ G.Adj v w ∧ w ≠ v)).card + G.degree v + 1 ≤ N := by
  have hdisj : Disjoint (Finset.univ.filter (fun w => ¬ G.Adj v w ∧ w ≠ v))
      (G.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    exact (Finset.mem_filter.mp hw).2.1 ((G.mem_neighborFinset v w).mp hw')
  have hsub : Finset.univ.filter (fun w => ¬ G.Adj v w ∧ w ≠ v) ∪ G.neighborFinset v ⊆
      Finset.univ.erase v := by
    intro w hw
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    rcases Finset.mem_union.mp hw with h | h
    · exact (Finset.mem_filter.mp h).2.2
    · exact (G.ne_of_adj ((G.mem_neighborFinset v w).mp h)).symm
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin] at h1
  have hN : 0 < N := Fin.pos v
  have hdeg : G.degree v = (G.neighborFinset v).card := rfl
  omega

/-- The labelling property (LAB) in dimension `m` with density `δ`: for every set `H` of pairs
in which every element of either side lies in at most `δ * 2 ^ m` pairs, the two sides can be
labelled by the vertices of `Q_m` so that no pair of `H` gets labels at Hamming distance at
most `1`. -/
def LabellingProperty (δ : ℝ) (m : ℕ) : Prop :=
  ∀ H : Finset (Fin (2 ^ m) × Fin (2 ^ m)),
    (∀ x, ((H.filter (fun p => p.1 = x)).card : ℝ) ≤ δ * 2 ^ m) →
    (∀ y, ((H.filter (fun p => p.2 = y)).card : ℝ) ≤ δ * 2 ^ m) →
    ∃ f g : (Fin m → Bool) → Fin (2 ^ m), Function.Injective f ∧ Function.Injective g ∧
      ∀ a a', (Finset.univ.filter (fun i => a i ≠ a' i)).card ≤ 1 → (f a, g a') ∉ H

/-- If the labelling property holds in dimension `m` with density `δ`, then every graph on
`2 ^ (m + 1)` vertices with minimum degree above `(1 - δ / 2) * 2 ^ (m + 1)` contains
`Q_{m+1}`. -/
theorem hypercube_isContained_of_labelling (δ : ℝ) (m : ℕ) (hlab : LabellingProperty δ m)
    (G : SimpleGraph (Fin (2 ^ (m + 1)))) [DecidableRel G.Adj]
    (hG : ∀ v, (G.degree v : ℝ) > (1 - δ / 2) * 2 ^ (m + 1)) :
    (hypercube (m + 1)).IsContained G := by
  -- a bisection of the vertex set
  obtain ⟨e⟩ : Nonempty (Fin (2 ^ m) ⊕ Fin (2 ^ m) ≃ Fin (2 ^ (m + 1))) :=
    ⟨finSumFinEquiv.trans (finCongr (by ring))⟩
  -- every vertex has at most `δ * 2 ^ m` non-neighbours
  have hpow : (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m := by ring
  have hnon : ∀ v, ((Finset.univ.filter (fun w => ¬ G.Adj v w ∧ w ≠ v)).card : ℝ)
      ≤ δ * 2 ^ m := by
    intro v
    have h1 := card_nonadj_add_degree_le G v
    have h2 : ((Finset.univ.filter (fun w => ¬ G.Adj v w ∧ w ≠ v)).card : ℝ) + G.degree v + 1
        ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast h1
    have h3 := hG v
    rw [hpow] at h2 h3
    nlinarith
  -- the pairs that must be avoided
  set H : Finset (Fin (2 ^ m) × Fin (2 ^ m)) :=
    Finset.univ.filter (fun p => ¬ G.Adj (e (Sum.inl p.1)) (e (Sum.inr p.2))) with hH
  have hmem : ∀ p, p ∈ H ↔ ¬ G.Adj (e (Sum.inl p.1)) (e (Sum.inr p.2)) := by
    intro p
    rw [hH, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hX : ∀ x, ((H.filter (fun p => p.1 = x)).card : ℝ) ≤ δ * 2 ^ m := by
    intro x
    refine le_trans ?_ (hnon (e (Sum.inl x)))
    have : (H.filter (fun p => p.1 = x)).card ≤
        (Finset.univ.filter (fun w => ¬ G.Adj (e (Sum.inl x)) w ∧ w ≠ e (Sum.inl x))).card := by
      apply Finset.card_le_card_of_injOn (fun p => e (Sum.inr p.2))
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
        obtain ⟨hp1, hp2⟩ := hp
        have hp1' := (hmem p).mp hp1
        rw [hp2] at hp1'
        exact ⟨Finset.mem_univ _, hp1', fun h => Sum.inr_ne_inl (e.injective h)⟩
      · intro p hp q hq hpq
        rw [Finset.mem_coe, Finset.mem_filter] at hp hq
        have h2 : p.2 = q.2 := Sum.inr.inj (e.injective hpq)
        exact Prod.ext (hp.2.trans hq.2.symm) h2
    exact_mod_cast this
  have hY : ∀ y, ((H.filter (fun p => p.2 = y)).card : ℝ) ≤ δ * 2 ^ m := by
    intro y
    refine le_trans ?_ (hnon (e (Sum.inr y)))
    have : (H.filter (fun p => p.2 = y)).card ≤
        (Finset.univ.filter (fun w => ¬ G.Adj (e (Sum.inr y)) w ∧ w ≠ e (Sum.inr y))).card := by
      apply Finset.card_le_card_of_injOn (fun p => e (Sum.inl p.1))
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
        obtain ⟨hp1, hp2⟩ := hp
        have hp1' := (hmem p).mp hp1
        rw [hp2] at hp1'
        exact ⟨Finset.mem_univ _, fun h => hp1' h.symm,
          fun h => Sum.inl_ne_inr (e.injective h)⟩
      · intro p hp q hq hpq
        rw [Finset.mem_coe, Finset.mem_filter] at hp hq
        have h1 : p.1 = q.1 := Sum.inl.inj (e.injective hpq)
        exact Prod.ext h1 (hp.2.trans hq.2.symm)
    exact_mod_cast this
  obtain ⟨f, g, hf, hg, hfg⟩ := hlab H hX hY
  have hadj : ∀ a a' : Fin m → Bool, (Finset.univ.filter (fun i => a i ≠ a' i)).card ≤ 1 →
      G.Adj (e (Sum.inl (f a))) (e (Sum.inr (g a'))) := by
    intro a a' h
    by_contra hna
    exact hfg a a' h ((hmem (f a, g a')).mpr hna)
  -- even vertices go to the first half, odd vertices to the second half
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin (m + 1) → Bool) → Fin (2 ^ (m + 1)), ∀ v, φ v =
      if wt v % 2 = 0 then e (Sum.inl (f (initBits v))) else e (Sum.inr (g (initBits v))) :=
    ⟨_, fun _ => rfl⟩
  have hφadj : ∀ v w, (hypercube (m + 1)).Adj v w → G.Adj (φ v) (φ w) := by
    intro v w hvw
    have hc : (Finset.univ.filter (fun i => v i ≠ w i)).card = 1 := hypercube_adj.mp hvw
    have hc' : (Finset.univ.filter (fun i => w i ≠ v i)).card = 1 := hypercube_adj.mp hvw.symm
    have hpar := wt_add_wt v w
    rw [hc] at hpar
    have hd := initBits_dist_le v w
    rw [hc] at hd
    have hd' := initBits_dist_le w v
    rw [hc'] at hd'
    rw [hφ v, hφ w]
    by_cases hv : wt v % 2 = 0
    · have hw : ¬ wt w % 2 = 0 := by omega
      rw [if_pos hv, if_neg hw]
      exact hadj _ _ hd
    · have hw : wt w % 2 = 0 := by omega
      rw [if_neg hv, if_pos hw]
      exact (hadj _ _ hd').symm
  have hφinj : Function.Injective φ := by
    intro v w hvw
    rw [hφ v, hφ w] at hvw
    by_cases hv : wt v % 2 = 0 <;> by_cases hw : wt w % 2 = 0
    · rw [if_pos hv, if_pos hw] at hvw
      exact eq_of_initBits_eq (hf (Sum.inl.inj (e.injective hvw))) (by omega)
    · rw [if_pos hv, if_neg hw] at hvw
      exact absurd (e.injective hvw) Sum.inl_ne_inr
    · rw [if_neg hv, if_pos hw] at hvw
      exact absurd (e.injective hvw) Sum.inr_ne_inl
    · rw [if_neg hv, if_neg hw] at hvw
      exact eq_of_initBits_eq (hg (Sum.inr.inj (e.injective hvw))) (by omega)
  exact ⟨⟨⟨φ, fun {a b} h => hφadj a b h⟩, hφinj⟩⟩

end Reduction

open Finset

/- ### Averages on a finite type -/

/-- The average of a real function on a finite type. -/
noncomputable def avg {Ω : Type*} [Fintype Ω] (G : Ω → ℝ) : ℝ :=
  (∑ ω, G ω) / Fintype.card Ω

section Avg

variable {Ω : Type*} [Fintype Ω]

lemma avg_const [Nonempty Ω] (c : ℝ) : avg (fun _ : Ω => c) = c := by
  have h : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

lemma sum_eq_card_mul_avg [Nonempty Ω] (G : Ω → ℝ) :
    ∑ ω, G ω = Fintype.card Ω * avg G := by
  have h : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold avg
  field_simp

lemma avg_le_avg {G G' : Ω → ℝ} (h : ∀ ω, G ω ≤ G' ω) : avg G ≤ avg G' :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun ω _ => h ω)) (Nat.cast_nonneg _)

lemma avg_mul_left (c : ℝ) (G : Ω → ℝ) : avg (fun ω => c * G ω) = c * avg G := by
  rw [avg, avg, ← Finset.mul_sum, mul_div_assoc]

lemma avg_mul_right (c : ℝ) (G : Ω → ℝ) : avg (fun ω => G ω * c) = avg G * c := by
  rw [avg, avg, ← Finset.sum_mul, div_mul_eq_mul_div]

lemma avg_sub (G G' : Ω → ℝ) : avg (fun ω => G ω - G' ω) = avg G - avg G' := by
  rw [avg, avg, avg, Finset.sum_sub_distrib, sub_div]

lemma avg_le_of_le [Nonempty Ω] {G : Ω → ℝ} {c : ℝ} (h : ∀ ω, G ω ≤ c) : avg G ≤ c := by
  calc avg G ≤ avg (fun _ : Ω => c) := avg_le_avg h
    _ = c := avg_const c

end Avg

/- ### Hoeffding's lemma on a finite type -/

/-- **Hoeffding's lemma** for the uniform measure on a finite type: if the values of `h` lie in
an interval of length `c`, then the average of `exp (lam * (h - avg h))` is at most
`exp (lam ^ 2 * c ^ 2 / 8)`. -/
lemma hoeffding_finite {Ω : Type*} [Fintype Ω] [Nonempty Ω] (h : Ω → ℝ) (c : ℝ)
    (hc : ∀ ω ω', h ω - h ω' ≤ c) (lam : ℝ) :
    avg (fun ω => Real.exp (lam * (h ω - avg h))) ≤ Real.exp (lam ^ 2 * c ^ 2 / 8) := by
  classical
  let _ : MeasurableSpace Ω := ⊤
  have : MeasurableSingletonClass Ω := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : MeasureTheory.Measure Ω, μ = (PMF.uniformOfFintype Ω).toMeasure :=
    ⟨_, rfl⟩
  have : MeasureTheory.IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  -- integrals are averages
  have hint : ∀ f : Ω → ℝ, ∫ ω, f ω ∂μ = avg f := by
    intro f
    rw [hμ, PMF.integral_eq_sum, avg, Finset.sum_div]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    field_simp
  have hc0 : 0 ≤ c := by
    obtain ⟨ω⟩ := ‹Nonempty Ω›
    simpa using hc ω ω
  obtain ⟨ω₀, -, hmin⟩ := Finset.exists_min_image Finset.univ h Finset.univ_nonempty
  have hb : ∀ᵐ ω ∂μ, h ω ∈ Set.Icc (h ω₀) (h ω₀ + c) :=
    Filter.Eventually.of_forall
      (fun ω => ⟨hmin ω (Finset.mem_univ _), by linarith [hc ω ω₀]⟩)
  have hsub := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := h)
    measurable_from_top.aemeasurable hb
  have hm := hsub.mgf_le lam
  rw [ProbabilityTheory.mgf, hint, hint] at hm
  refine hm.trans (le_of_eq ?_)
  congr 1
  have h1 : ‖h ω₀ + c - h ω₀‖ = c := by
    rw [add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg hc0]
  push_cast
  rw [h1]
  ring

/- ### Mixing two points of a product space -/

section Mix

variable {ι α : Type*} [DecidableEq ι]

/-- `mix S ω' ω` takes the coordinates in `S` from `ω'` and the other coordinates from `ω`. -/
def mix (S : Finset ι) (ω' ω : ι → α) : ι → α :=
  fun i => if i ∈ S then ω' i else ω i

lemma mix_apply_of_mem {S : Finset ι} {i : ι} (hi : i ∈ S) (ω' ω : ι → α) :
    mix S ω' ω i = ω' i := if_pos hi

lemma mix_apply_of_not_mem {S : Finset ι} {i : ι} (hi : i ∉ S) (ω' ω : ι → α) :
    mix S ω' ω i = ω i := if_neg hi

lemma mix_empty (ω' ω : ι → α) : mix ∅ ω' ω = ω := by
  funext i
  simp [mix]

lemma mix_univ [Fintype ι] (ω' ω : ι → α) : mix Finset.univ ω' ω = ω' := by
  funext i
  simp [mix]

lemma mix_mix_swap (S : Finset ι) (ω' ω : ι → α) :
    mix S (mix S ω' ω) (mix S ω ω') = ω' := by
  funext i
  by_cases hi : i ∈ S <;> simp [mix, hi]

/-- Resampling `S ∪ {i}` is resampling `i` and then `S`. -/
lemma mix_mix_singleton {S : Finset ι} {i : ι} (hi : i ∉ S) (ω' ω'' ω : ι → α) :
    mix S ω' (mix {i} ω'' ω) = mix (insert i S) (mix {i} ω'' ω') ω := by
  funext j
  by_cases hj : j ∈ S
  · have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [mix, hj, hji]
  · by_cases hji : j = i
    · subst hji
      simp [mix, hj]
    · simp [mix, hj, hji]

/-- Mixing two independent uniform points gives a uniform point. -/
lemma sum_sum_mix [Fintype ι] [Fintype α] (S : Finset ι) (K : (ι → α) → ℝ) :
    ∑ ω' : ι → α, ∑ ω : ι → α, K (mix S ω' ω) = Fintype.card (ι → α) * ∑ ρ, K ρ := by
  let Ψ : (ι → α) × (ι → α) ≃ (ι → α) × (ι → α) :=
    { toFun := fun p => (mix S p.1 p.2, mix S p.2 p.1)
      invFun := fun p => (mix S p.1 p.2, mix S p.2 p.1)
      left_inv := fun p => Prod.ext (mix_mix_swap S p.1 p.2) (mix_mix_swap S p.2 p.1)
      right_inv := fun p => Prod.ext (mix_mix_swap S p.1 p.2) (mix_mix_swap S p.2 p.1) }
  calc ∑ ω' : ι → α, ∑ ω : ι → α, K (mix S ω' ω)
      = ∑ p : (ι → α) × (ι → α), K (Ψ p).1 := by
        rw [Fintype.sum_prod_type]
        rfl
    _ = ∑ p : (ι → α) × (ι → α), K p.1 := Equiv.sum_comp Ψ (fun p => K p.1)
    _ = ∑ ρ : ι → α, ∑ _ρ' : ι → α, K ρ := by rw [Fintype.sum_prod_type]
    _ = Fintype.card (ι → α) * ∑ ρ, K ρ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [Finset.mul_sum]

end Mix

/- ### Resampling a set of coordinates -/

section Resample

variable {ι α : Type*} [DecidableEq ι] [Fintype ι] [Fintype α]

/-- The average of `F` over the coordinates in `S`, the other coordinates being those of `ω`. -/
noncomputable def resample (S : Finset ι) (F : (ι → α) → ℝ) (ω : ι → α) : ℝ :=
  avg (fun ω' => F (mix S ω' ω))

lemma resample_empty [Nonempty α] (F : (ι → α) → ℝ) (ω : ι → α) : resample ∅ F ω = F ω := by
  simp only [resample, mix_empty]
  exact avg_const _

lemma resample_univ (F : (ι → α) → ℝ) (ω : ι → α) : resample Finset.univ F ω = avg F := by
  simp only [resample, mix_univ]

lemma resample_insert [Nonempty α] {S : Finset ι} {i : ι} (hi : i ∉ S) (G : (ι → α) → ℝ)
    (ω : ι → α) :
    resample (insert i S) G ω = avg (fun ω'' => resample S G (mix {i} ω'' ω)) := by
  have hcard : (Fintype.card (ι → α) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : ∑ ω'' : ι → α, ∑ ω' : ι → α, G (mix S ω' (mix {i} ω'' ω)) =
      Fintype.card (ι → α) * ∑ ρ, G (mix (insert i S) ρ ω) := by
    rw [← sum_sum_mix {i} (fun ρ => G (mix (insert i S) ρ ω))]
    refine Finset.sum_congr rfl (fun ω'' _ => Finset.sum_congr rfl (fun ω' _ => ?_))
    rw [mix_mix_singleton hi]
  simp only [resample, avg]
  rw [← Finset.sum_div, h1]
  field_simp

end Resample

/- ### The bounded differences inequality -/

section McDiarmid

variable {ι α : Type*} [DecidableEq ι] [Fintype ι] [Fintype α] [Nonempty α]

/-- The moment generating function bound behind McDiarmid's inequality. -/
theorem mgf_le_of_bounded_differences (F : (ι → α) → ℝ) (c : ι → ℝ)
    (hF : ∀ i ω ω', (∀ j, j ≠ i → ω j = ω' j) → F ω - F ω' ≤ c i) (lam : ℝ) :
    avg (fun ω => Real.exp (lam * (F ω - avg F))) ≤
      Real.exp (lam ^ 2 * (∑ i, c i ^ 2) / 8) := by
  have key : ∀ S : Finset ι, ∀ ω,
      avg (fun ω' => Real.exp (lam * (F (mix S ω' ω) - resample S F ω))) ≤
        Real.exp (lam ^ 2 * (∑ i ∈ S, c i ^ 2) / 8) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro ω
      simp only [mix_empty, resample_empty, sub_self, mul_zero, Real.exp_zero, Finset.sum_empty,
        zero_div]
      exact le_of_eq (avg_const 1)
    | insert i S hi ih =>
      intro ω
      -- the function of the new coordinate
      obtain ⟨h, hh⟩ : ∃ h : (ι → α) → ℝ, ∀ ω'', h ω'' = resample S F (mix {i} ω'' ω) :=
        ⟨_, fun _ => rfl⟩
      have havg : resample (insert i S) F ω = avg h := by
        rw [resample_insert hi]
        exact congrArg avg (funext (fun ω'' => (hh ω'').symm))
      -- bounded differences of `h`
      have hbd : ∀ ω'' ω''', h ω'' - h ω''' ≤ c i := by
        intro ω'' ω'''
        rw [hh, hh, resample, resample, ← avg_sub]
        refine avg_le_of_le (fun ω' => ?_)
        refine hF i _ _ (fun j hj => ?_)
        by_cases hjS : j ∈ S
        · simp [mix, hjS]
        · simp [mix, hjS, hj]
      -- decompose the average
      have hstep : avg (fun ρ => Real.exp (lam * (F (mix (insert i S) ρ ω) -
            resample (insert i S) F ω))) =
          avg (fun ω'' => avg (fun ω' => Real.exp (lam * (F (mix S ω' (mix {i} ω'' ω)) -
            resample (insert i S) F ω)))) := by
        have := resample_insert hi
          (fun η => Real.exp (lam * (F η - resample (insert i S) F ω))) ω
        simpa only [resample] using this
      rw [hstep]
      calc avg (fun ω'' => avg (fun ω' => Real.exp (lam * (F (mix S ω' (mix {i} ω'' ω)) -
              resample (insert i S) F ω))))
          ≤ avg (fun ω'' => Real.exp (lam * (h ω'' - avg h)) *
              Real.exp (lam ^ 2 * (∑ j ∈ S, c j ^ 2) / 8)) := by
            refine avg_le_avg (fun ω'' => ?_)
            have hfac : ∀ ω', Real.exp (lam * (F (mix S ω' (mix {i} ω'' ω)) -
                  resample (insert i S) F ω)) =
                Real.exp (lam * (h ω'' - avg h)) *
                  Real.exp (lam * (F (mix S ω' (mix {i} ω'' ω)) -
                    resample S F (mix {i} ω'' ω))) := by
              intro ω'
              rw [← Real.exp_add, havg, hh]
              congr 1
              ring
            rw [funext hfac, avg_mul_left]
            exact mul_le_mul_of_nonneg_left (ih _) (Real.exp_pos _).le
        _ = avg (fun ω'' => Real.exp (lam * (h ω'' - avg h))) *
              Real.exp (lam ^ 2 * (∑ j ∈ S, c j ^ 2) / 8) := avg_mul_right _ _
        _ ≤ Real.exp (lam ^ 2 * c i ^ 2 / 8) *
              Real.exp (lam ^ 2 * (∑ j ∈ S, c j ^ 2) / 8) :=
            mul_le_mul_of_nonneg_right (hoeffding_finite h (c i) hbd lam) (Real.exp_pos _).le
        _ = Real.exp (lam ^ 2 * (∑ j ∈ insert i S, c j ^ 2) / 8) := by
            rw [← Real.exp_add, Finset.sum_insert hi]
            congr 1
            ring
  have := key Finset.univ (Classical.arbitrary (ι → α))
  simpa only [mix_univ, resample_univ] using this

/-- **McDiarmid's inequality, upper tail, counting form.** -/
theorem card_ge_le_of_bounded_differences (F : (ι → α) → ℝ) (c : ι → ℝ)
    (hF : ∀ i ω ω', (∀ j, j ≠ i → ω j = ω' j) → F ω - F ω' ≤ c i) {t : ℝ} (ht : 0 ≤ t)
    (hV : 0 < ∑ i, c i ^ 2) :
    (((Finset.univ : Finset (ι → α)).filter (fun ω => avg F + t ≤ F ω)).card : ℝ) ≤
      Fintype.card (ι → α) * Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = ∑ i, c i ^ 2 := ⟨_, rfl⟩
  rw [← hVdef] at hV ⊢
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = 4 * t / V := ⟨_, rfl⟩
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have hcard : (0 : ℝ) < Fintype.card (ι → α) := by exact_mod_cast Fintype.card_pos
  have hmgf := mgf_le_of_bounded_differences F c hF lam
  rw [← hVdef] at hmgf
  -- Markov's inequality
  have hpt : ∀ ω : ι → α, (if avg F + t ≤ F ω then (1 : ℝ) else 0) ≤
      Real.exp (lam * (F ω - avg F)) * Real.exp (-(lam * t)) := by
    intro ω
    rw [← Real.exp_add]
    split_ifs with hω
    · rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      nlinarith
    · exact (Real.exp_pos _).le
  have hsum : (((Finset.univ : Finset (ι → α)).filter (fun ω => avg F + t ≤ F ω)).card : ℝ) ≤
      ∑ ω : ι → α, Real.exp (lam * (F ω - avg F)) * Real.exp (-(lam * t)) := by
    rw [Finset.card_filter]
    push_cast
    exact Finset.sum_le_sum (fun ω _ => hpt ω)
  have havg : ∑ ω : ι → α, Real.exp (lam * (F ω - avg F)) =
      Fintype.card (ι → α) * avg (fun ω => Real.exp (lam * (F ω - avg F))) :=
    sum_eq_card_mul_avg _
  calc (((Finset.univ : Finset (ι → α)).filter (fun ω => avg F + t ≤ F ω)).card : ℝ)
      ≤ ∑ ω : ι → α, Real.exp (lam * (F ω - avg F)) * Real.exp (-(lam * t)) := hsum
    _ = Fintype.card (ι → α) * avg (fun ω => Real.exp (lam * (F ω - avg F))) *
          Real.exp (-(lam * t)) := by rw [← Finset.sum_mul, havg]
    _ ≤ Fintype.card (ι → α) * Real.exp (lam ^ 2 * V / 8) * Real.exp (-(lam * t)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left hmgf hcard.le
    _ = Fintype.card (ι → α) * Real.exp (-2 * t ^ 2 / V) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        rw [hlam]
        field_simp
        ring

/-- **McDiarmid's inequality, lower tail, counting form.** -/
theorem card_le_le_of_bounded_differences (F : (ι → α) → ℝ) (c : ι → ℝ)
    (hF : ∀ i ω ω', (∀ j, j ≠ i → ω j = ω' j) → F ω - F ω' ≤ c i) {t : ℝ} (ht : 0 ≤ t)
    (hV : 0 < ∑ i, c i ^ 2) :
    (((Finset.univ : Finset (ι → α)).filter (fun ω => F ω ≤ avg F - t)).card : ℝ) ≤
      Fintype.card (ι → α) * Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
  have hneg : ∀ i ω ω', (∀ j, j ≠ i → ω j = ω' j) → (-F ω) - (-F ω') ≤ c i := by
    intro i ω ω' h
    have := hF i ω' ω (fun j hj => (h j hj).symm)
    linarith
  have h := card_ge_le_of_bounded_differences (fun ω => -F ω) c hneg ht hV
  have havg : avg (fun ω : ι → α => -F ω) = -avg F := by
    rw [avg, avg, Finset.sum_neg_distrib, neg_div]
  rw [havg] at h
  refine le_trans (le_of_eq ?_) h
  congr 2
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> intro hω <;> linarith

end McDiarmid

/- ### Independence of events on disjoint sets of coordinates -/

section Independence

variable {ι α : Type*} [DecidableEq ι] [Fintype ι] [Fintype α] [DecidableEq α]

/-- Two events of a finite product space that are determined by disjoint sets of coordinates
are independent (counting form). -/
lemma card_inter_mul_card_of_disjoint (A B : Finset (ι → α)) (VA VB : Finset ι)
    (hd : Disjoint VA VB)
    (hA : ∀ ω ω', (∀ i ∈ VA, ω i = ω' i) → (ω ∈ A ↔ ω' ∈ A))
    (hB : ∀ ω ω', (∀ i ∈ VB, ω i = ω' i) → (ω ∈ B ↔ ω' ∈ B)) :
    (A ∩ B).card * Fintype.card (ι → α) = A.card * B.card := by
  have hoff : ∀ i ∈ VB, i ∉ VA := fun i hi h => Finset.disjoint_left.mp hd h hi
  rw [← Finset.card_univ, ← Finset.card_product, ← Finset.card_product]
  refine Finset.card_nbij' (fun p => (mix VA p.1 p.2, mix VA p.2 p.1))
    (fun p => (mix VA p.1 p.2, mix VA p.2 p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_inter] at hp
    rw [Finset.mem_coe, Finset.mem_product]
    constructor
    · exact (hA _ _ (fun i hi => mix_apply_of_mem hi _ _)).mpr hp.1.1
    · exact (hB _ _ (fun i hi => mix_apply_of_not_mem (hoff i hi) _ _)).mpr hp.1.2
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_product] at hp
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_inter]
    refine ⟨⟨?_, ?_⟩, Finset.mem_univ _⟩
    · exact (hA _ _ (fun i hi => mix_apply_of_mem hi _ _)).mpr hp.1
    · exact (hB _ _ (fun i hi => mix_apply_of_not_mem (hoff i hi) _ _)).mpr hp.2
  · intro p _
    exact Prod.ext (mix_mix_swap VA p.1 p.2) (mix_mix_swap VA p.2 p.1)
  · intro p _
    exact Prod.ext (mix_mix_swap VA p.1 p.2) (mix_mix_swap VA p.2 p.1)

end Independence

/- ### The local lemma -/

section LocalLemma

variable {ι α J : Type*} [DecidableEq ι] [Fintype ι] [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype J] [DecidableEq J]

/-- **The Lovász local lemma** (symmetric form with an explicit lower bound, counting form) for
events on a finite product space. The event `E j` is determined by the coordinates in `V j`;
two events are neighbours if their sets of coordinates meet. If every event has at most `D`
neighbours and proportion at most `x * (1 - x) ^ D`, then the proportion of the points that
avoid all events is at least `(1 - x) ^ |J|`. -/
theorem card_avoid_ge_of_local_lemma (E : J → Finset (ι → α)) (V : J → Finset ι) (D : ℕ)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hdet : ∀ j ω ω', (∀ i ∈ V j, ω i = ω' i) → (ω ∈ E j ↔ ω' ∈ E j))
    (hdeg : ∀ j, ((Finset.univ : Finset J).filter
      (fun j' => j' ≠ j ∧ ¬ Disjoint (V j) (V j'))).card ≤ D)
    (hp : ∀ j, ((E j).card : ℝ) ≤ x * (1 - x) ^ D * Fintype.card (ι → α)) :
    (1 - x) ^ Fintype.card J * Fintype.card (ι → α) ≤
      (((Finset.univ : Finset (ι → α)).filter (fun ω => ∀ j, ω ∉ E j)).card : ℝ) := by
  have hN : (0 : ℝ) < Fintype.card (ι → α) := by exact_mod_cast Fintype.card_pos
  have h1x : 0 ≤ 1 - x := by linarith
  obtain ⟨G, hG⟩ : ∃ G : Finset J → Finset (ι → α),
      ∀ S ω, ω ∈ G S ↔ ∀ j ∈ S, ω ∉ E j :=
    ⟨fun S => Finset.univ.filter (fun ω => ∀ j ∈ S, ω ∉ E j), fun S ω => by simp⟩
  -- the sets `G S` decrease
  have hGmono : ∀ S S', S ⊆ S' → G S' ⊆ G S := by
    intro S S' hSS' ω hω
    rw [hG] at hω ⊢
    exact fun j hj => hω j (hSS' hj)
  -- inserting one event
  have hGins : ∀ S j, ((G (insert j S)).card : ℝ) = (G S).card - (E j ∩ G S).card := by
    intro S j
    have h1 : G (insert j S) = G S \ E j := by
      ext ω
      rw [Finset.mem_sdiff, hG, hG]
      constructor
      · intro h
        exact ⟨fun j' hj' => h j' (Finset.mem_insert_of_mem hj'),
          h j (Finset.mem_insert_self j S)⟩
      · rintro ⟨h1, h2⟩ j' hj'
        rcases Finset.mem_insert.mp hj' with rfl | hj'
        · exact h2
        · exact h1 j' hj'
    have h2 := Finset.card_inter_add_card_sdiff (G S) (E j)
    have h3 : (((G S ∩ E j).card + (G S \ E j).card : ℕ) : ℝ) = ((G S).card : ℝ) := by
      exact_mod_cast h2
    rw [h1, Finset.inter_comm (E j) (G S)]
    push_cast at h3
    linarith
  -- `G S` is determined by the coordinates of the events in `S`
  have hGdet : ∀ S ω ω', (∀ i ∈ S.biUnion V, ω i = ω' i) → (ω ∈ G S ↔ ω' ∈ G S) := by
    intro S ω ω' h
    rw [hG, hG]
    refine forall₂_congr (fun j hj => ?_)
    rw [hdet j ω ω' (fun i hi => h i (Finset.mem_biUnion.mpr ⟨j, hj, hi⟩))]
  -- the main claim, by strong induction on the size of `S`
  have key : ∀ n, ∀ S : Finset J, S.card = n → ∀ j, j ∉ S →
      ((E j ∩ G S).card : ℝ) ≤ x * (G S).card := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hS j hj
      obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = S.filter (fun j' => ¬ Disjoint (V j) (V j')) := ⟨_, rfl⟩
      obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = S.filter (fun j' => Disjoint (V j) (V j')) := ⟨_, rfl⟩
      have hunion : S₂ ∪ S₁ = S := by
        rw [hS₁, hS₂]
        exact Finset.filter_union_filter_not_eq _ S
      have hS₂sub : S₂ ⊆ S := by
        rw [hS₂]
        exact Finset.filter_subset _ S
      have hS₁card : S₁.card ≤ D := by
        refine le_trans (Finset.card_le_card ?_) (hdeg j)
        intro j' hj'
        rw [hS₁, Finset.mem_filter] at hj'
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, fun h => hj (h ▸ hj'.1), hj'.2⟩
      -- removing the neighbours of `j` one at a time
      have h3 : ∀ T : Finset J, T ⊆ S₁ →
          (1 - x) ^ T.card * (G S₂).card ≤ ((G (S₂ ∪ T)).card : ℝ) := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
          intro _
          simp
        | insert j' T hj' ihT =>
          intro hT
          have hTsub : T ⊆ S₁ := (Finset.subset_insert j' T).trans hT
          have hj'S₁ : j' ∈ S₁ := hT (Finset.mem_insert_self j' T)
          have hj'S : j' ∈ S := by
            rw [hS₁] at hj'S₁
            exact (Finset.mem_filter.mp hj'S₁).1
          have hnot : j' ∉ S₂ ∪ T := by
            rw [Finset.mem_union]
            rintro (h | h)
            · rw [hS₂, Finset.mem_filter] at h
              rw [hS₁, Finset.mem_filter] at hj'S₁
              exact hj'S₁.2 h.2
            · exact hj' h
          have hsub : S₂ ∪ T ⊆ S := by
            intro a ha
            rcases Finset.mem_union.mp ha with h | h
            · exact hS₂sub h
            · have := hTsub h
              rw [hS₁] at this
              exact (Finset.mem_filter.mp this).1
          have hlt : (S₂ ∪ T).card < n := by
            rw [← hS]
            exact Finset.card_lt_card ⟨hsub, fun h => hnot (h hj'S)⟩
          have hA := ih (S₂ ∪ T).card hlt (S₂ ∪ T) rfl j' hnot
          have hI := ihT hTsub
          rw [Finset.union_insert, hGins, Finset.card_insert_of_notMem hj', pow_succ]
          nlinarith [mul_le_mul_of_nonneg_right hI h1x]
      have h3' := h3 S₁ (subset_refl _)
      rw [hunion] at h3'
      -- independence of `E j` and `G S₂`
      have hdisj : Disjoint (V j) (S₂.biUnion V) := by
        rw [Finset.disjoint_biUnion_right]
        intro j' hj'
        rw [hS₂, Finset.mem_filter] at hj'
        exact hj'.2
      have hind := card_inter_mul_card_of_disjoint (E j) (G S₂) (V j) (S₂.biUnion V) hdisj
        (hdet j) (hGdet S₂)
      have hind' : ((E j ∩ G S₂).card : ℝ) * Fintype.card (ι → α) =
          ((E j).card : ℝ) * (G S₂).card := by exact_mod_cast hind
      have hg : (0 : ℝ) ≤ (G S₂).card := Nat.cast_nonneg _
      have h2 : ((E j ∩ G S₂).card : ℝ) ≤ x * (1 - x) ^ D * (G S₂).card := by
        apply le_of_mul_le_mul_right _ hN
        calc ((E j ∩ G S₂).card : ℝ) * Fintype.card (ι → α)
            = (E j).card * (G S₂).card := hind'
          _ ≤ x * (1 - x) ^ D * Fintype.card (ι → α) * (G S₂).card :=
              mul_le_mul_of_nonneg_right (hp j) hg
          _ = x * (1 - x) ^ D * (G S₂).card * Fintype.card (ι → α) := by ring
      have h1 : ((E j ∩ G S).card : ℝ) ≤ (E j ∩ G S₂).card := by
        exact_mod_cast Finset.card_le_card
          (Finset.inter_subset_inter (subset_refl _) (hGmono S₂ S hS₂sub))
      have hpow : (1 - x) ^ D ≤ (1 - x) ^ S₁.card :=
        pow_le_pow_of_le_one h1x (by linarith) hS₁card
      calc ((E j ∩ G S).card : ℝ) ≤ (E j ∩ G S₂).card := h1
        _ ≤ x * (1 - x) ^ D * (G S₂).card := h2
        _ ≤ x * ((1 - x) ^ S₁.card * (G S₂).card) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hg) hx0
        _ ≤ x * (G S).card := mul_le_mul_of_nonneg_left h3' hx0
  -- all events
  have hall : ∀ S : Finset J, (1 - x) ^ S.card * Fintype.card (ι → α) ≤ ((G S).card : ℝ) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have hempty : G ∅ = Finset.univ := by
        ext ω
        simp [hG]
      simp [hempty]
    | insert j S hj ih =>
      rw [hGins, Finset.card_insert_of_notMem hj, pow_succ]
      have hk := key S.card S rfl j hj
      nlinarith [mul_le_mul_of_nonneg_right ih h1x]
  have hfinal := hall Finset.univ
  have hGuniv : G Finset.univ =
      (Finset.univ : Finset (ι → α)).filter (fun ω => ∀ j, ω ∉ E j) := by
    ext ω
    simp [hG]
  rw [Finset.card_univ, hGuniv] at hfinal
  exact hfinal

end LocalLemma

/- ### Constraints on distinct coordinates -/

section Eval

variable {ι α : Type*} [DecidableEq ι] [Fintype ι] [Fintype α] [Nonempty α]

/-- A coordinate of a uniform point of `ι → α` is a uniform point of `α`. -/
lemma avg_comp_eval (r : ι) (G : α → ℝ) : avg (fun τ : ι → α => G (τ r)) = avg G := by
  have hrest : (Fintype.card ({j // j ≠ r} → α) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hα : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum : ∑ τ : ι → α, G (τ r) = Fintype.card ({j // j ≠ r} → α) * ∑ t, G t := by
    calc ∑ τ : ι → α, G (τ r)
        = ∑ p : α × ({j // j ≠ r} → α), G p.1 :=
          Equiv.sum_comp (Equiv.funSplitAt r α) (fun p => G p.1)
      _ = ∑ t : α, ∑ _q : {j // j ≠ r} → α, G t := by rw [Fintype.sum_prod_type]
      _ = Fintype.card ({j // j ≠ r} → α) * ∑ t, G t := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [Finset.mul_sum]
  have hcard : (Fintype.card (ι → α) : ℝ) =
      Fintype.card α * Fintype.card ({j // j ≠ r} → α) := by
    rw [Fintype.card_congr (Equiv.funSplitAt r α), Fintype.card_prod]
    push_cast
    ring
  simp only [avg]
  rw [hsum, hcard]
  field_simp

/-- The number of the points whose coordinate `r` lies in `A`. -/
lemma card_eval_mem [DecidableEq α] (r : ι) (A : Finset α) :
    (((Finset.univ : Finset (ι → α)).filter (fun τ => τ r ∈ A)).card : ℝ) =
      Fintype.card (ι → α) * ((A.card : ℝ) / Fintype.card α) := by
  have h := avg_comp_eval (ι := ι) r (fun t : α => if t ∈ A then (1 : ℝ) else 0)
  have hΩ : (Fintype.card (ι → α) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : ∑ τ : ι → α, (if τ r ∈ A then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun τ : ι → α => τ r ∈ A)).card : ℝ) := by
    simp
  have h2 : ∑ t : α, (if t ∈ A then (1 : ℝ) else 0) = (A.card : ℝ) := by
    simp
  simp only [avg] at h
  rw [h1, h2] at h
  rw [← h]
  field_simp

/-- Constraints on distinct coordinates are independent: the number of the points that satisfy
all of them is given by the product of the proportions. -/
lemma card_forall_eval_mem [DecidableEq α] {β : Type*} [DecidableEq β] (S : Finset β)
    (r : β → ι) (hr : Set.InjOn r (S : Set β)) (A : β → Finset α) :
    (((Finset.univ : Finset (ι → α)).filter (fun τ => ∀ b ∈ S, τ (r b) ∈ A b)).card : ℝ) =
      Fintype.card (ι → α) * ∏ b ∈ S, ((A b).card : ℝ) / Fintype.card α := by
  have hΩ : (0 : ℝ) < Fintype.card (ι → α) := by exact_mod_cast Fintype.card_pos
  induction S using Finset.induction_on with
  | empty => simp
  | insert b S hb ih =>
    have hrS : Set.InjOn r (S : Set β) :=
      hr.mono (by rw [Finset.coe_insert]; exact Set.subset_insert _ _)
    have ih' := ih hrS
    obtain ⟨E₁, hE₁⟩ : ∃ E₁ : Finset (ι → α),
        E₁ = Finset.univ.filter (fun τ => τ (r b) ∈ A b) := ⟨_, rfl⟩
    obtain ⟨E₂, hE₂⟩ : ∃ E₂ : Finset (ι → α),
        E₂ = Finset.univ.filter (fun τ => ∀ b' ∈ S, τ (r b') ∈ A b') := ⟨_, rfl⟩
    have hE : (Finset.univ : Finset (ι → α)).filter
        (fun τ => ∀ b' ∈ insert b S, τ (r b') ∈ A b') = E₁ ∩ E₂ := by
      ext τ
      rw [hE₁, hE₂]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
        Finset.forall_mem_insert]
    have hdisj : Disjoint ({r b} : Finset ι) (S.image r) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_image]
      rintro ⟨b', hb', hbb'⟩
      have hmem1 : b' ∈ (↑(insert b S) : Set β) :=
        Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb')
      have hmem2 : b ∈ (↑(insert b S) : Set β) :=
        Finset.mem_coe.mpr (Finset.mem_insert_self b S)
      have hbeq : b' = b := hr hmem1 hmem2 hbb'
      exact hb (hbeq ▸ hb')
    have hdet₁ : ∀ ω ω' : ι → α, (∀ i ∈ ({r b} : Finset ι), ω i = ω' i) →
        (ω ∈ E₁ ↔ ω' ∈ E₁) := by
      intro ω ω' h
      rw [hE₁]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [h (r b) (Finset.mem_singleton_self _)]
    have hdet₂ : ∀ ω ω' : ι → α, (∀ i ∈ S.image r, ω i = ω' i) → (ω ∈ E₂ ↔ ω' ∈ E₂) := by
      intro ω ω' h
      rw [hE₂]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine forall₂_congr (fun b' hb' => ?_)
      rw [h (r b') (Finset.mem_image_of_mem r hb')]
    have hind := card_inter_mul_card_of_disjoint E₁ E₂ {r b} (S.image r) hdisj hdet₁ hdet₂
    have hind' : ((E₁ ∩ E₂).card : ℝ) * Fintype.card (ι → α) = (E₁.card : ℝ) * E₂.card := by
      exact_mod_cast hind
    have h1 : (E₁.card : ℝ) = Fintype.card (ι → α) * (((A b).card : ℝ) / Fintype.card α) := by
      rw [hE₁]
      exact card_eval_mem (r b) (A b)
    have h2 : (E₂.card : ℝ) =
        Fintype.card (ι → α) * ∏ b' ∈ S, ((A b').card : ℝ) / Fintype.card α := by
      rw [hE₂]
      exact ih'
    rw [hE, Finset.prod_insert hb]
    apply mul_right_cancel₀ hΩ.ne'
    rw [hind', h1, h2]
    ring

end Eval

/- ### Blocks: the cosets of a code of minimum distance 3 -/

section Blocks

variable {m k : ℕ}

/-- The value of `t` at the index `n`, and `false` outside the domain of `t`. -/
def extBit (t : Fin k → Bool) (n : ℕ) : Bool := if h : n < k then t ⟨n, h⟩ else false

lemma extBit_val (t : Fin k → Bool) (i : Fin k) : extBit t i.val = t i := by
  simp [extBit]

lemma extBit_xor (t t' : Fin k → Bool) (n : ℕ) :
    extBit (fun i => Bool.xor (t i) (t' i)) n = Bool.xor (extBit t n) (extBit t' n) := by
  unfold extBit
  split_ifs <;> simp

/-- Flip the three coordinates `3i`, `3i+1`, `3i+2` of `a` for every `i` with `t i = true`.
These translations form a code of minimum distance 3; its cosets are the blocks. -/
def shift (t : Fin k → Bool) (a : Fin m → Bool) : Fin m → Bool :=
  fun j => Bool.xor (a j) (extBit t (j.val / 3))

lemma shift_shift (t t' : Fin k → Bool) (a : Fin m → Bool) :
    shift t (shift t' a) = shift (fun i => Bool.xor (t' i) (t i)) a := by
  funext j
  simp only [shift, extBit_xor]
  cases a j <;> cases extBit t' (j.val / 3) <;> cases extBit t (j.val / 3) <;> rfl

lemma shift_self (t : Fin k → Bool) (a : Fin m → Bool) : shift t (shift t a) = a := by
  funext j
  simp only [shift]
  cases a j <;> cases extBit t (j.val / 3) <;> rfl

lemma shift_false (a : Fin m → Bool) : shift (fun _ : Fin k => false) a = a := by
  funext j
  simp only [shift, extBit]
  split_ifs <;> simp

/-- The first coordinate of every triple. -/
def firstBits (hk : 3 * k ≤ m) (a : Fin m → Bool) : Fin k → Bool :=
  fun i => a ⟨3 * i.val, lt_of_lt_of_le (by have := i.isLt; omega) hk⟩

lemma firstBits_shift (hk : 3 * k ≤ m) (t : Fin k → Bool) (a : Fin m → Bool) (i : Fin k) :
    firstBits hk (shift t a) i = Bool.xor (firstBits hk a i) (t i) := by
  simp only [firstBits, shift]
  rw [Nat.mul_div_cancel_left _ (by norm_num : 0 < 3), extBit_val]

/-- The representative of the block of `a`: the translate of `a` in which the first
coordinate of every triple is `false`. -/
def rep (hk : 3 * k ≤ m) (a : Fin m → Bool) : Fin m → Bool := shift (firstBits hk a) a

lemma rep_shift (hk : 3 * k ≤ m) (t : Fin k → Bool) (a : Fin m → Bool) :
    rep hk (shift t a) = rep hk a := by
  unfold rep
  rw [shift_shift]
  congr 1
  funext i
  rw [firstBits_shift]
  cases firstBits hk a i <;> cases t i <;> rfl

/-- The set of the coordinates in which two points differ. -/
def diffSet (a a' : Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter (fun j => a j ≠ a' j)

lemma diffSet_subset_union (a a' w : Fin m → Bool) :
    diffSet a a' ⊆ diffSet a w ∪ diffSet a' w := by
  intro j hj
  simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hj ⊢
  by_cases h1 : a j = w j
  · right
    intro h2
    exact hj (h1.trans h2.symm)
  · left
    exact h1

/-- Two distinct points that differ in at most two coordinates lie in different blocks. -/
lemma rep_ne_of_close (hk : 3 * k ≤ m) {a a' : Fin m → Bool} (hne : a ≠ a')
    (hclose : (diffSet a a').card ≤ 2) : rep hk a ≠ rep hk a' := by
  intro hrep
  obtain ⟨s, hs⟩ : ∃ s : Fin k → Bool,
      s = fun i => Bool.xor (firstBits hk a i) (firstBits hk a' i) := ⟨_, rfl⟩
  -- `a'` is a translate of `a`
  have ha' : a' = shift s a := by
    have h1 : shift (firstBits hk a') (rep hk a') = a' := by
      unfold rep
      exact shift_self _ _
    rw [← h1, ← hrep]
    unfold rep
    rw [shift_shift, hs]
  -- some triple is flipped
  have hex : ∃ i, s i = true := by
    by_contra hcon
    have hall : s = fun _ => false := by
      funext i
      by_contra hi
      exact hcon ⟨i, by simpa using hi⟩
    rw [hall, shift_false] at ha'
    exact hne ha'.symm
  obtain ⟨i, hi⟩ := hex
  -- the three coordinates of this triple
  have hlt : ∀ c : Fin 3, 3 * i.val + c.val < m := fun c => by
    have := i.isLt
    have := c.isLt
    omega
  obtain ⟨e, he⟩ : ∃ e : Fin 3 → Fin m, ∀ c, (e c).val = 3 * i.val + c.val :=
    ⟨fun c => ⟨3 * i.val + c.val, hlt c⟩, fun _ => rfl⟩
  have hinj : Function.Injective e := by
    intro c c' h
    have h1 := congrArg Fin.val h
    rw [he, he] at h1
    exact Fin.ext (by omega)
  have hsub : Finset.univ.image e ⊆ diffSet a a' := by
    intro j hj
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hj
    simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hdiv : (e c).val / 3 = i.val := by
      rw [he]
      have := c.isLt
      omega
    have hval : a' (e c) = Bool.xor (a (e c)) true := by
      rw [ha']
      simp only [shift]
      rw [hdiv, extBit_val, hi]
    rw [hval]
    cases a (e c) <;> simp
  have hcard : (Finset.univ.image e).card = 3 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have := Finset.card_le_card hsub
  omega

/-- The closed neighbourhood of a point of the cube. -/
def nbhd (w : Fin m → Bool) : Finset (Fin m → Bool) :=
  Finset.univ.filter (fun a => (diffSet a w).card ≤ 1)

lemma mem_nbhd {a w : Fin m → Bool} : a ∈ nbhd w ↔ (diffSet a w).card ≤ 1 := by
  simp [nbhd]

/-- The points of a closed neighbourhood lie in distinct blocks. -/
lemma rep_injOn_nbhd (hk : 3 * k ≤ m) (w : Fin m → Bool) :
    Set.InjOn (rep hk) (nbhd w : Set (Fin m → Bool)) := by
  intro a ha a' ha' h
  by_contra hne
  refine rep_ne_of_close hk hne ?_ h
  have h1 := mem_nbhd.mp (Finset.mem_coe.mp ha)
  have h2 := mem_nbhd.mp (Finset.mem_coe.mp ha')
  calc (diffSet a a').card ≤ (diffSet a w ∪ diffSet a' w).card :=
        Finset.card_le_card (diffSet_subset_union a a' w)
    _ ≤ (diffSet a w).card + (diffSet a' w).card := Finset.card_union_le _ _
    _ ≤ 2 := by omega

/-- The point `w` and the points obtained from `w` by flipping one coordinate. -/
def flipAt (w : Fin m → Bool) : Option (Fin m) → (Fin m → Bool)
  | none => w
  | some i => Function.update w i (!w i)

lemma card_nbhd_le (w : Fin m → Bool) : (nbhd w).card ≤ m + 1 := by
  have hsub : nbhd w ⊆ (Finset.univ : Finset (Option (Fin m))).image (flipAt w) := by
    intro a ha
    rw [mem_nbhd] at ha
    rw [Finset.mem_image]
    rcases Nat.lt_or_ge (diffSet a w).card 1 with h0 | h1
    · refine ⟨none, Finset.mem_univ _, ?_⟩
      have hempty : diffSet a w = ∅ := Finset.card_eq_zero.mp (by omega)
      show w = a
      funext j
      by_contra hj
      have hmem : j ∈ diffSet a w := by
        simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h => hj h.symm
      rw [hempty] at hmem
      exact absurd hmem (Finset.notMem_empty j)
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (le_antisymm ha h1)
      refine ⟨some i, Finset.mem_univ _, ?_⟩
      show Function.update w i (!w i) = a
      funext j
      by_cases hji : j = i
      · subst hji
        have hmem : j ∈ diffSet a w := by
          rw [hi]
          exact Finset.mem_singleton_self j
        simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rw [Function.update_self]
        revert hmem
        cases a j <;> cases w j <;> simp
      · have hnot : j ∉ diffSet a w := by
          rw [hi, Finset.mem_singleton]
          exact hji
        simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
        rw [Function.update_of_ne hji]
        exact hnot.symm
  calc (nbhd w).card ≤ ((Finset.univ : Finset (Option (Fin m))).image (flipAt w)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Option (Fin m))).card := Finset.card_image_le
    _ = m + 1 := by simp

/-- The placement: every block is translated by the amount given at its representative, and
the result is labelled by `φ`. -/
def place (hk : 3 * k ≤ m) (φ : (Fin m → Bool) → Fin (2 ^ m))
    (τ : (Fin m → Bool) → (Fin k → Bool)) (a : Fin m → Bool) : Fin (2 ^ m) :=
  φ (shift (τ (rep hk a)) a)

lemma place_injective (hk : 3 * k ≤ m) {φ : (Fin m → Bool) → Fin (2 ^ m)}
    (hφ : Function.Injective φ) (τ : (Fin m → Bool) → (Fin k → Bool)) :
    Function.Injective (place hk φ τ) := by
  intro a a' h
  have h1 : shift (τ (rep hk a)) a = shift (τ (rep hk a')) a' := hφ h
  have h2 : rep hk a = rep hk a' := by
    rw [← rep_shift hk (τ (rep hk a)) a, h1, rep_shift]
  rw [h2] at h1
  have h3 := congrArg (shift (τ (rep hk a'))) h1
  rwa [shift_self, shift_self] at h3

/-- The label at `a` depends only on the translation of the block of `a`. -/
lemma place_congr (hk : 3 * k ≤ m) (φ : (Fin m → Bool) → Fin (2 ^ m))
    {τ τ' : (Fin m → Bool) → (Fin k → Bool)} {a : Fin m → Bool}
    (h : τ (rep hk a) = τ' (rep hk a)) : place hk φ τ a = place hk φ τ' a := by
  simp only [place, h]

/-- The proportion of the translates of `a` whose label lies in `D`. -/
noncomputable def rho (k : ℕ) (φ : (Fin m → Bool) → Fin (2 ^ m)) (a : Fin m → Bool)
    (D : Finset (Fin (2 ^ m))) : ℝ :=
  ((Finset.univ.filter (fun t : Fin k → Bool => φ (shift t a) ∈ D)).card : ℝ) / 2 ^ k

/-- The labels of a closed neighbourhood are independent: the number of the translation
patterns for which no label of the closed neighbourhood of `w` lies in `D` is given by the
product of the proportions. -/
theorem card_avoid_nbhd (hk : 3 * k ≤ m) (φ : (Fin m → Bool) → Fin (2 ^ m))
    (w : Fin m → Bool) (D : Finset (Fin (2 ^ m))) :
    (((Finset.univ : Finset ((Fin m → Bool) → (Fin k → Bool))).filter
      (fun τ => ∀ a ∈ nbhd w, place hk φ τ a ∉ D)).card : ℝ) =
      Fintype.card ((Fin m → Bool) → (Fin k → Bool)) * ∏ a ∈ nbhd w, (1 - rho k φ a D) := by
  have h := card_forall_eval_mem (ι := Fin m → Bool) (α := Fin k → Bool) (nbhd w) (rep hk)
    (rep_injOn_nbhd hk w)
    (fun a => Finset.univ.filter (fun t : Fin k → Bool => φ (shift t a) ∉ D))
  refine Eq.trans
    (congrArg (fun F : Finset ((Fin m → Bool) → (Fin k → Bool)) => (F.card : ℝ)) ?_)
    (h.trans ?_)
  · ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  · congr 1
    refine Finset.prod_congr rfl (fun a _ => ?_)
    have hpos : (0 : ℝ) < 2 ^ k := by positivity
    have hcardR : (Fintype.card (Fin k → Bool) : ℝ) = 2 ^ k := by simp
    have hc : ((Finset.univ.filter (fun t : Fin k → Bool => φ (shift t a) ∈ D)).card : ℝ) +
        ((Finset.univ.filter (fun t : Fin k → Bool => φ (shift t a) ∉ D)).card : ℝ) = 2 ^ k := by
      have h4 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin k → Bool))) (fun t => φ (shift t a) ∈ D)
      rw [Finset.card_univ] at h4
      rw [← hcardR]
      exact_mod_cast h4
    rw [rho, div_eq_iff (by rw [hcardR]; exact hpos.ne'), hcardR]
    field_simp
    linarith

end Blocks

/- ### Candidates of a place -/

section Candidates

variable {m k : ℕ}

lemma self_mem_nbhd (w : Fin m → Bool) : w ∈ nbhd w := by
  rw [mem_nbhd]
  have h : diffSet w w = ∅ := by
    ext j
    simp [diffSet]
  rw [h]
  simp

/-- The neighbourhood of `y` in `H`. -/
def nbY (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (y : Fin (2 ^ m)) : Finset (Fin (2 ^ m)) :=
  Finset.univ.filter (fun x => (x, y) ∈ H)

/-- The candidates of the place `w`: the vertices `y` that are not adjacent in `H` to any
label of the closed neighbourhood of `w`. -/
def cand (hk : 3 * k ≤ m) (φ : (Fin m → Bool) → Fin (2 ^ m))
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (τ : (Fin m → Bool) → (Fin k → Bool))
    (w : Fin m → Bool) : Finset (Fin (2 ^ m)) :=
  Finset.univ.filter (fun y => ∀ a ∈ nbhd w, (place hk φ τ a, y) ∉ H)

lemma mem_cand {hk : 3 * k ≤ m} {φ : (Fin m → Bool) → Fin (2 ^ m)}
    {H : Finset (Fin (2 ^ m) × Fin (2 ^ m))} {τ : (Fin m → Bool) → (Fin k → Bool)}
    {w : Fin m → Bool} {y : Fin (2 ^ m)} :
    y ∈ cand hk φ H τ w ↔ ∀ a ∈ nbhd w, (place hk φ τ a, y) ∉ H := by
  simp [cand]

/-- The candidates of `w` depend only on the translations of the blocks that meet the closed
neighbourhood of `w`. -/
lemma cand_congr (hk : 3 * k ≤ m) (φ : (Fin m → Bool) → Fin (2 ^ m))
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) {τ τ' : (Fin m → Bool) → (Fin k → Bool)}
    (w : Fin m → Bool) (h : ∀ r ∈ (nbhd w).image (rep hk), τ r = τ' r) :
    cand hk φ H τ w = cand hk φ H τ' w := by
  ext y
  rw [mem_cand, mem_cand]
  refine forall₂_congr (fun a ha => ?_)
  rw [place_congr hk φ (h _ (Finset.mem_image_of_mem _ ha))]

/-- The probability that `y` is a candidate of `w`. -/
noncomputable def candProb (k : ℕ) (φ : (Fin m → Bool) → Fin (2 ^ m))
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (w : Fin m → Bool) (y : Fin (2 ^ m)) : ℝ :=
  ∏ a ∈ nbhd w, (1 - rho k φ a (nbY H y))

lemma card_filter_mem_cand (hk : 3 * k ≤ m) (φ : (Fin m → Bool) → Fin (2 ^ m))
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (w : Fin m → Bool) (y : Fin (2 ^ m)) :
    (((Finset.univ : Finset ((Fin m → Bool) → (Fin k → Bool))).filter
      (fun τ => y ∈ cand hk φ H τ w)).card : ℝ) =
      Fintype.card ((Fin m → Bool) → (Fin k → Bool)) * candProb k φ H w y := by
  refine Eq.trans
    (congrArg (fun F : Finset ((Fin m → Bool) → (Fin k → Bool)) => (F.card : ℝ)) ?_)
    (card_avoid_nbhd hk φ w (nbY H y))
  ext τ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mem_cand]
  refine forall₂_congr (fun a _ => ?_)
  simp only [nbY, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The expected number of candidates of `w`. -/
lemma avg_card_cand (hk : 3 * k ≤ m) (φ : (Fin m → Bool) → Fin (2 ^ m))
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (w : Fin m → Bool) :
    avg (fun τ : (Fin m → Bool) → (Fin k → Bool) => ((cand hk φ H τ w).card : ℝ)) =
      ∑ y, candProb k φ H w y := by
  have hN : (Fintype.card ((Fin m → Bool) → (Fin k → Bool)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have h1 : ∀ τ : (Fin m → Bool) → (Fin k → Bool), ((cand hk φ H τ w).card : ℝ) =
      ∑ y : Fin (2 ^ m), (if y ∈ cand hk φ H τ w then (1 : ℝ) else 0) := by
    intro τ
    simp
  have h2 : ∀ y : Fin (2 ^ m),
      ∑ τ : (Fin m → Bool) → (Fin k → Bool), (if y ∈ cand hk φ H τ w then (1 : ℝ) else 0) =
        Fintype.card ((Fin m → Bool) → (Fin k → Bool)) * candProb k φ H w y := by
    intro y
    rw [← card_filter_mem_cand hk φ H w y]
    simp
  simp only [avg]
  rw [Finset.sum_congr rfl (fun τ _ => h1 τ), Finset.sum_comm,
    Finset.sum_congr rfl (fun y _ => h2 y), ← Finset.mul_sum]
  field_simp

lemma candProb_ge (φ : (Fin m → Bool) → Fin (2 ^ m)) (H : Finset (Fin (2 ^ m) × Fin (2 ^ m)))
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hreg : ∀ a y, rho k φ a (nbY H y) ≤ θ)
    (w : Fin m → Bool) (y : Fin (2 ^ m)) : (1 - θ) ^ (m + 1) ≤ candProb k φ H w y := by
  have h1 : (1 - θ) ^ (nbhd w).card ≤ candProb k φ H w y := by
    rw [candProb, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun a _ => by linarith) (fun a _ => by linarith [hreg a y])
  exact le_trans (pow_le_pow_of_le_one (by linarith) (by linarith) (card_nbhd_le w)) h1

/-- Changing the translation of one block changes the number of candidates of `w` by at most
the maximum degree, and not at all if the block does not meet the closed neighbourhood. -/
lemma card_cand_sub_le (hk : 3 * k ≤ m) (φ : (Fin m → Bool) → Fin (2 ^ m))
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (Δ : ℝ)
    (hdegX : ∀ x, ((Finset.univ.filter (fun y => (x, y) ∈ H)).card : ℝ) ≤ Δ)
    (w r : Fin m → Bool) (τ τ' : (Fin m → Bool) → (Fin k → Bool))
    (h : ∀ j, j ≠ r → τ j = τ' j) :
    ((cand hk φ H τ w).card : ℝ) - (cand hk φ H τ' w).card ≤
      if r ∈ (nbhd w).image (rep hk) then Δ else 0 := by
  split_ifs with hr
  · obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp hr
    have hsub : cand hk φ H τ w \ cand hk φ H τ' w ⊆
        Finset.univ.filter (fun y => (place hk φ τ' a₀, y) ∈ H) := by
      intro y hy
      rw [Finset.mem_sdiff, mem_cand, mem_cand] at hy
      obtain ⟨hy1, hy2⟩ := hy
      by_contra hcon
      apply hy2
      intro a ha
      by_cases haa : rep hk a = rep hk a₀
      · have haeq : a = a₀ :=
          rep_injOn_nbhd hk w (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr ha₀) haa
        rw [haeq]
        simpa using hcon
      · rw [← place_congr hk φ (h _ haa)]
        exact hy1 a ha
    have h1 : ((cand hk φ H τ w).card : ℝ) ≤
        ((cand hk φ H τ w \ cand hk φ H τ' w).card : ℝ) + (cand hk φ H τ' w).card := by
      exact_mod_cast Finset.card_le_card_sdiff_add_card
    have h2 : ((cand hk φ H τ w \ cand hk φ H τ' w).card : ℝ) ≤ Δ :=
      le_trans (by exact_mod_cast Finset.card_le_card hsub) (hdegX (place hk φ τ' a₀))
    linarith
  · have heq : cand hk φ H τ w = cand hk φ H τ' w :=
      cand_congr hk φ H w (fun r' hr' => h r' (fun hrr => hr (hrr ▸ hr')))
    rw [heq]
    simp

/-- **The number of candidates of one place is concentrated.** If every block is regular
(`rho ≤ θ`) and the degrees are at most `Δ`, the proportion of the translation patterns for
which `w` has fewer than `(1 - θ) ^ (m + 1) * 2 ^ m / 2` candidates is exponentially small. -/
theorem card_few_cand_le (hk : 3 * k ≤ m) (φ : (Fin m → Bool) → Fin (2 ^ m))
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (θ Δ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hΔ : 0 < Δ) (hreg : ∀ a y, rho k φ a (nbY H y) ≤ θ)
    (hdegX : ∀ x, ((Finset.univ.filter (fun y => (x, y) ∈ H)).card : ℝ) ≤ Δ)
    (w : Fin m → Bool) :
    (((Finset.univ : Finset ((Fin m → Bool) → (Fin k → Bool))).filter
      (fun τ => ((cand hk φ H τ w).card : ℝ) < (1 - θ) ^ (m + 1) * 2 ^ m / 2)).card : ℝ) ≤
      Fintype.card ((Fin m → Bool) → (Fin k → Bool)) *
        Real.exp (-((1 - θ) ^ (m + 1) * 2 ^ m) ^ 2 / (2 * (m + 1) * Δ ^ 2)) := by
  obtain ⟨F, hF⟩ : ∃ F : ((Fin m → Bool) → (Fin k → Bool)) → ℝ,
      ∀ τ, F τ = ((cand hk φ H τ w).card : ℝ) := ⟨_, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : (Fin m → Bool) → ℝ,
      ∀ r, c r = if r ∈ (nbhd w).image (rep hk) then Δ else 0 := ⟨_, fun _ => rfl⟩
  have hbd : ∀ r τ τ', (∀ j, j ≠ r → τ j = τ' j) → F τ - F τ' ≤ c r := by
    intro r τ τ' h
    rw [hF, hF, hc]
    exact card_cand_sub_le hk φ H Δ hdegX w r τ τ' h
  -- the sum of the squares of the differences
  have hV : ∑ r, c r ^ 2 = ((nbhd w).image (rep hk)).card * Δ ^ 2 := by
    have h1 : ∀ r, c r ^ 2 = if r ∈ (nbhd w).image (rep hk) then Δ ^ 2 else 0 := by
      intro r
      rw [hc]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun r _ => h1 r), Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
  have hcard1 : 1 ≤ ((nbhd w).image (rep hk)).card :=
    Finset.card_pos.mpr ⟨rep hk w, Finset.mem_image_of_mem _ (self_mem_nbhd w)⟩
  have hcard2 : ((nbhd w).image (rep hk)).card ≤ m + 1 :=
    le_trans Finset.card_image_le (card_nbhd_le w)
  have hVpos : 0 < ∑ r, c r ^ 2 := by
    rw [hV]
    have : (1 : ℝ) ≤ ((nbhd w).image (rep hk)).card := by exact_mod_cast hcard1
    positivity
  have hVle : ∑ r, c r ^ 2 ≤ (m + 1) * Δ ^ 2 := by
    rw [hV]
    have : (((nbhd w).image (rep hk)).card : ℝ) ≤ m + 1 := by exact_mod_cast hcard2
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  -- the mean
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (1 - θ) ^ (m + 1) * 2 ^ m := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by
    rw [hp]
    have : 0 ≤ 1 - θ := by linarith
    positivity
  have hmean : p ≤ avg F := by
    have h1 : avg F = ∑ y, candProb k φ H w y := by
      rw [← avg_card_cand hk φ H w]
      exact congrArg avg (funext hF)
    rw [h1, hp]
    calc (1 - θ) ^ (m + 1) * 2 ^ m = ∑ _y : Fin (2 ^ m), (1 - θ) ^ (m + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ ∑ y, candProb k φ H w y :=
          Finset.sum_le_sum (fun y _ => candProb_ge φ H θ hθ0 hθ1 hreg w y)
  have hmc := card_le_le_of_bounded_differences F c hbd (t := p / 2) (by linarith) hVpos
  have hN : (0 : ℝ) ≤ Fintype.card ((Fin m → Bool) → (Fin k → Bool)) := Nat.cast_nonneg _
  rw [← hp]
  calc (((Finset.univ : Finset ((Fin m → Bool) → (Fin k → Bool))).filter
        (fun τ => ((cand hk φ H τ w).card : ℝ) < p / 2)).card : ℝ)
      ≤ (((Finset.univ : Finset ((Fin m → Bool) → (Fin k → Bool))).filter
          (fun τ => F τ ≤ avg F - p / 2)).card : ℝ) := by
        have hsub : (Finset.univ : Finset ((Fin m → Bool) → (Fin k → Bool))).filter
            (fun τ => ((cand hk φ H τ w).card : ℝ) < p / 2) ⊆
            Finset.univ.filter (fun τ => F τ ≤ avg F - p / 2) := by
          intro τ hτ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
          rw [hF]
          linarith
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ Fintype.card ((Fin m → Bool) → (Fin k → Bool)) *
          Real.exp (-2 * (p / 2) ^ 2 / ∑ r, c r ^ 2) := hmc
    _ ≤ Fintype.card ((Fin m → Bool) → (Fin k → Bool)) *
          Real.exp (-p ^ 2 / (2 * (m + 1) * Δ ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hN
        apply Real.exp_le_exp.mpr
        have hD : (0 : ℝ) < (m + 1) * Δ ^ 2 := by positivity
        rw [div_le_div_iff₀ hVpos (by positivity)]
        nlinarith [sq_nonneg p, mul_nonneg (sq_nonneg p) hVpos.le,
          mul_le_mul_of_nonneg_left hVle (sq_nonneg p)]

end Candidates

/- ### All places at once -/

section AllPlaces

variable {m k : ℕ}

/-- Two points with the same representative are translates of each other. -/
lemma exists_shift_of_rep_eq (hk : 3 * k ≤ m) {a a' : Fin m → Bool}
    (h : rep hk a = rep hk a') : ∃ t : Fin k → Bool, a' = shift t a := by
  obtain ⟨s, hs⟩ : ∃ s : Fin k → Bool,
      s = fun i => Bool.xor (firstBits hk a i) (firstBits hk a' i) := ⟨_, rfl⟩
  refine ⟨s, ?_⟩
  have h1 : shift (firstBits hk a') (rep hk a') = a' := by
    unfold rep
    exact shift_self _ _
  rw [← h1, ← h]
  unfold rep
  rw [shift_shift, hs]

lemma mem_nbhd_comm {a w : Fin m → Bool} : a ∈ nbhd w ↔ w ∈ nbhd a := by
  have h : diffSet a w = diffSet w a := by
    ext j
    simp [diffSet, ne_comm]
  rw [mem_nbhd, mem_nbhd, h]

/-- The number of the places whose closed neighbourhood meets a given block. -/
lemma card_places_near_block_le (hk : 3 * k ≤ m) (r : Fin m → Bool) :
    ((Finset.univ : Finset (Fin m → Bool)).filter
      (fun w => r ∈ (nbhd w).image (rep hk))).card ≤ 2 ^ k * (m + 1) := by
  have hsub : (Finset.univ : Finset (Fin m → Bool)).filter
      (fun w => r ∈ (nbhd w).image (rep hk)) ⊆
      (Finset.univ : Finset (Fin k → Bool)).biUnion (fun t => nbhd (shift t r)) := by
    intro w hw
    rw [Finset.mem_filter] at hw
    obtain ⟨a, ha, har⟩ := Finset.mem_image.mp hw.2
    -- `r` is its own representative, so `a` is a translate of `r`
    have hrr : rep hk r = rep hk a := by
      rw [← har]
      exact rep_shift hk (firstBits hk a) a
    obtain ⟨t, ht⟩ := exists_shift_of_rep_eq hk hrr
    rw [Finset.mem_biUnion]
    refine ⟨t, Finset.mem_univ _, ?_⟩
    rw [← ht]
    exact mem_nbhd_comm.mp ha
  calc ((Finset.univ : Finset (Fin m → Bool)).filter
        (fun w => r ∈ (nbhd w).image (rep hk))).card
      ≤ ((Finset.univ : Finset (Fin k → Bool)).biUnion (fun t => nbhd (shift t r))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ t : Fin k → Bool, (nbhd (shift t r)).card := Finset.card_biUnion_le
    _ ≤ ∑ _t : Fin k → Bool, (m + 1) := Finset.sum_le_sum (fun t _ => card_nbhd_le _)
    _ = 2 ^ k * (m + 1) := by simp

/-- The number of the places whose candidates depend on a block that also matters for `w`. -/
lemma card_dependent_le (hk : 3 * k ≤ m) (w : Fin m → Bool) :
    ((Finset.univ : Finset (Fin m → Bool)).filter
      (fun w' => w' ≠ w ∧
        ¬ Disjoint ((nbhd w).image (rep hk)) ((nbhd w').image (rep hk)))).card ≤
      (m + 1) * (2 ^ k * (m + 1)) := by
  have hsub : (Finset.univ : Finset (Fin m → Bool)).filter
      (fun w' => w' ≠ w ∧
        ¬ Disjoint ((nbhd w).image (rep hk)) ((nbhd w').image (rep hk))) ⊆
      ((nbhd w).image (rep hk)).biUnion
        (fun r => Finset.univ.filter (fun w' => r ∈ (nbhd w').image (rep hk))) := by
    intro w' hw'
    rw [Finset.mem_filter] at hw'
    obtain ⟨r, hr1, hr2⟩ := Finset.not_disjoint_iff.mp hw'.2.2
    rw [Finset.mem_biUnion]
    exact ⟨r, hr1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2⟩⟩
  calc ((Finset.univ : Finset (Fin m → Bool)).filter
        (fun w' => w' ≠ w ∧
          ¬ Disjoint ((nbhd w).image (rep hk)) ((nbhd w').image (rep hk)))).card
      ≤ (((nbhd w).image (rep hk)).biUnion
          (fun r => Finset.univ.filter (fun w' => r ∈ (nbhd w').image (rep hk)))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ r ∈ (nbhd w).image (rep hk),
          (Finset.univ.filter (fun w' => r ∈ (nbhd w').image (rep hk))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ (nbhd w).image (rep hk), 2 ^ k * (m + 1) :=
        Finset.sum_le_sum (fun r _ => card_places_near_block_le hk r)
    _ = ((nbhd w).image (rep hk)).card * (2 ^ k * (m + 1)) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (m + 1) * (2 ^ k * (m + 1)) :=
        Nat.mul_le_mul_right _ (le_trans Finset.card_image_le (card_nbhd_le w))

/-- **All places have many candidates for a positive proportion of the translation patterns.**
This is the local lemma applied to the events of `card_few_cand_le`. -/
theorem card_all_many_cand_ge (hk : 3 * k ≤ m) (φ : (Fin m → Bool) → Fin (2 ^ m))
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (θ Δ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hΔ : 0 < Δ) (hreg : ∀ a y, rho k φ a (nbY H y) ≤ θ)
    (hdegX : ∀ x, ((Finset.univ.filter (fun y => (x, y) ∈ H)).card : ℝ) ≤ Δ)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hx : Real.exp (-((1 - θ) ^ (m + 1) * 2 ^ m) ^ 2 / (2 * (m + 1) * Δ ^ 2)) ≤
      x * (1 - x) ^ ((m + 1) * (2 ^ k * (m + 1)))) :
    (1 - x) ^ (2 ^ m) * Fintype.card ((Fin m → Bool) → (Fin k → Bool)) ≤
      (((Finset.univ : Finset ((Fin m → Bool) → (Fin k → Bool))).filter
        (fun τ => ∀ w, (1 - θ) ^ (m + 1) * 2 ^ m / 2 ≤ ((cand hk φ H τ w).card : ℝ))).card : ℝ) := by
  have hN : (0 : ℝ) ≤ Fintype.card ((Fin m → Bool) → (Fin k → Bool)) := Nat.cast_nonneg _
  have h := card_avoid_ge_of_local_lemma (ι := Fin m → Bool) (α := Fin k → Bool)
    (J := Fin m → Bool)
    (fun w => (Finset.univ : Finset ((Fin m → Bool) → (Fin k → Bool))).filter
      (fun τ => ((cand hk φ H τ w).card : ℝ) < (1 - θ) ^ (m + 1) * 2 ^ m / 2))
    (fun w => (nbhd w).image (rep hk)) ((m + 1) * (2 ^ k * (m + 1))) x hx0 hx1
    (by
      intro w ω ω' hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [cand_congr hk φ H w hω])
    (fun w => card_dependent_le hk w)
    (by
      intro w
      refine le_trans (card_few_cand_le hk φ H θ Δ hθ0 hθ1 hΔ hreg hdegX w) ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hx hN)
  have hcard : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
  rw [hcard] at h
  refine le_trans h (le_of_eq ?_)
  refine congrArg (fun F : Finset ((Fin m → Bool) → (Fin k → Bool)) => (F.card : ℝ)) ?_
  ext τ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]

end AllPlaces

/- ### The places that admit a given vertex -/

section Places

variable {m k : ℕ}

/-- The expected number of the places that admit `y`. -/
lemma avg_card_places (hk : 3 * k ≤ m) (φ : (Fin m → Bool) → Fin (2 ^ m))
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (y : Fin (2 ^ m)) :
    avg (fun τ : (Fin m → Bool) → (Fin k → Bool) =>
      (((Finset.univ : Finset (Fin m → Bool)).filter
        (fun w => y ∈ cand hk φ H τ w)).card : ℝ)) = ∑ w, candProb k φ H w y := by
  have hN : (Fintype.card ((Fin m → Bool) → (Fin k → Bool)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have h1 : ∀ τ : (Fin m → Bool) → (Fin k → Bool),
      (((Finset.univ : Finset (Fin m → Bool)).filter
        (fun w => y ∈ cand hk φ H τ w)).card : ℝ) =
      ∑ w : Fin m → Bool, (if y ∈ cand hk φ H τ w then (1 : ℝ) else 0) := by
    intro τ
    simp
  have h2 : ∀ w : Fin m → Bool,
      ∑ τ : (Fin m → Bool) → (Fin k → Bool), (if y ∈ cand hk φ H τ w then (1 : ℝ) else 0) =
        Fintype.card ((Fin m → Bool) → (Fin k → Bool)) * candProb k φ H w y := by
    intro w
    rw [← card_filter_mem_cand hk φ H w y]
    simp
  simp only [avg]
  rw [Finset.sum_congr rfl (fun τ _ => h1 τ), Finset.sum_comm,
    Finset.sum_congr rfl (fun w _ => h2 w), ← Finset.mul_sum]
  field_simp

/-- Changing the translation of one block changes the number of the places that admit `y` by
at most `2 ^ k * (m + 1)`. -/
lemma card_places_sub_le (hk : 3 * k ≤ m) (φ : (Fin m → Bool) → Fin (2 ^ m))
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (y : Fin (2 ^ m)) (r : Fin m → Bool)
    (τ τ' : (Fin m → Bool) → (Fin k → Bool)) (h : ∀ j, j ≠ r → τ j = τ' j) :
    (((Finset.univ : Finset (Fin m → Bool)).filter
        (fun w => y ∈ cand hk φ H τ w)).card : ℝ) -
      (((Finset.univ : Finset (Fin m → Bool)).filter
        (fun w => y ∈ cand hk φ H τ' w)).card : ℝ) ≤ 2 ^ k * (m + 1) := by
  obtain ⟨A, hA⟩ : ∃ A : Finset (Fin m → Bool),
      A = Finset.univ.filter (fun w => y ∈ cand hk φ H τ w) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset (Fin m → Bool),
      B = Finset.univ.filter (fun w => y ∈ cand hk φ H τ' w) := ⟨_, rfl⟩
  rw [← hA, ← hB]
  have hsub : A \ B ⊆ Finset.univ.filter (fun w => r ∈ (nbhd w).image (rep hk)) := by
    intro w hw
    rw [Finset.mem_sdiff, hA, hB, Finset.mem_filter, Finset.mem_filter] at hw
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hr
    have heq : cand hk φ H τ w = cand hk φ H τ' w :=
      cand_congr hk φ H w (fun r' hr' => h r' (fun hrr => hr (hrr ▸ hr')))
    exact hw.2 ⟨Finset.mem_univ _, heq ▸ hw.1.2⟩
  have h1 : (A \ B).card ≤ 2 ^ k * (m + 1) :=
    le_trans (Finset.card_le_card hsub) (card_places_near_block_le hk r)
  have h3 : (A.card : ℝ) ≤ ((A \ B).card : ℝ) + B.card := by
    exact_mod_cast Finset.card_le_card_sdiff_add_card
  have h4 : ((A \ B).card : ℝ) ≤ 2 ^ k * (m + 1) := by exact_mod_cast h1
  linarith

/-- **The number of the places that admit `y` is concentrated.** -/
theorem card_few_places_le (hk : 3 * k ≤ m) (φ : (Fin m → Bool) → Fin (2 ^ m))
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hreg : ∀ a y, rho k φ a (nbY H y) ≤ θ) (y : Fin (2 ^ m)) :
    (((Finset.univ : Finset ((Fin m → Bool) → (Fin k → Bool))).filter
      (fun τ => (((Finset.univ : Finset (Fin m → Bool)).filter
        (fun w => y ∈ cand hk φ H τ w)).card : ℝ) < (1 - θ) ^ (m + 1) * 2 ^ m / 2)).card : ℝ) ≤
      Fintype.card ((Fin m → Bool) → (Fin k → Bool)) *
        Real.exp (-((1 - θ) ^ (m + 1) * 2 ^ m) ^ 2 / (2 * (2 ^ m * (2 ^ k * (m + 1)) ^ 2))) := by
  obtain ⟨F, hF⟩ : ∃ F : ((Fin m → Bool) → (Fin k → Bool)) → ℝ,
      ∀ τ, F τ = (((Finset.univ : Finset (Fin m → Bool)).filter
        (fun w => y ∈ cand hk φ H τ w)).card : ℝ) := ⟨_, fun _ => rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = (2 : ℝ) ^ k * ((m : ℝ) + 1) := ⟨_, rfl⟩
  have hc₀pos : 0 < c₀ := by
    rw [hc₀]
    positivity
  have hbd : ∀ (r : Fin m → Bool) (τ τ' : (Fin m → Bool) → (Fin k → Bool)),
      (∀ j, j ≠ r → τ j = τ' j) → F τ - F τ' ≤ (fun _ : Fin m → Bool => c₀) r := by
    intro r τ τ' h
    show F τ - F τ' ≤ c₀
    rw [hF, hF, hc₀]
    exact card_places_sub_le hk φ H y r τ τ' h
  have hV : ∑ _r : Fin m → Bool, c₀ ^ 2 = (2 : ℝ) ^ m * c₀ ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : (Fintype.card (Fin m → Bool) : ℝ) = 2 ^ m := by simp
    rw [hc]
  have hVpos : (0 : ℝ) < ∑ _r : Fin m → Bool, c₀ ^ 2 := by
    rw [hV]
    positivity
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (1 - θ) ^ (m + 1) * 2 ^ m := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by
    rw [hp]
    have : 0 ≤ 1 - θ := by linarith
    positivity
  have hmean : p ≤ avg F := by
    have h1 : avg F = ∑ w, candProb k φ H w y := by
      rw [← avg_card_places hk φ H y]
      exact congrArg avg (funext hF)
    rw [h1, hp]
    calc (1 - θ) ^ (m + 1) * 2 ^ m = ∑ _w : Fin m → Bool, (1 - θ) ^ (m + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hc : (Fintype.card (Fin m → Bool) : ℝ) = 2 ^ m := by simp
          rw [hc]
          ring
      _ ≤ ∑ w, candProb k φ H w y :=
          Finset.sum_le_sum (fun w _ => candProb_ge φ H θ hθ0 hθ1 hreg w y)
  have hmc : (((Finset.univ : Finset ((Fin m → Bool) → (Fin k → Bool))).filter
      (fun τ => F τ ≤ avg F - p / 2)).card : ℝ) ≤
      Fintype.card ((Fin m → Bool) → (Fin k → Bool)) *
        Real.exp (-2 * (p / 2) ^ 2 / ((2 : ℝ) ^ m * c₀ ^ 2)) := by
    rw [← hV]
    exact card_le_le_of_bounded_differences F (fun _ : Fin m → Bool => c₀) hbd
      (t := p / 2) (by linarith) hVpos
  rw [← hp]
  calc (((Finset.univ : Finset ((Fin m → Bool) → (Fin k → Bool))).filter
        (fun τ => (((Finset.univ : Finset (Fin m → Bool)).filter
          (fun w => y ∈ cand hk φ H τ w)).card : ℝ) < p / 2)).card : ℝ)
      ≤ (((Finset.univ : Finset ((Fin m → Bool) → (Fin k → Bool))).filter
          (fun τ => F τ ≤ avg F - p / 2)).card : ℝ) := by
        have hsub : (Finset.univ : Finset ((Fin m → Bool) → (Fin k → Bool))).filter
            (fun τ => (((Finset.univ : Finset (Fin m → Bool)).filter
              (fun w => y ∈ cand hk φ H τ w)).card : ℝ) < p / 2) ⊆
            Finset.univ.filter (fun τ => F τ ≤ avg F - p / 2) := by
          intro τ hτ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
          rw [hF]
          linarith
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ Fintype.card ((Fin m → Bool) → (Fin k → Bool)) *
          Real.exp (-2 * (p / 2) ^ 2 / ((2 : ℝ) ^ m * c₀ ^ 2)) := hmc
    _ = Fintype.card ((Fin m → Bool) → (Fin k → Bool)) *
          Real.exp (-p ^ 2 / (2 * (2 ^ m * (2 ^ k * (m + 1)) ^ 2))) := by
        congr 2
        rw [hc₀]
        have hD : (0 : ℝ) < 2 ^ m * (2 ^ k * ((m : ℝ) + 1)) ^ 2 := by positivity
        field_simp

end Places

/- ### The second moment: covariances at one place -/

section Covariance

/-- A product of numbers in `[0, 1]` changes by at most the sum of the changes of the
factors. -/
lemma abs_prod_sub_prod_le {β : Type*} [DecidableEq β] (S : Finset β) (f g : β → ℝ)
    (hf : ∀ b ∈ S, 0 ≤ f b ∧ f b ≤ 1) (hg : ∀ b ∈ S, 0 ≤ g b ∧ g b ≤ 1) :
    |∏ b ∈ S, f b - ∏ b ∈ S, g b| ≤ ∑ b ∈ S, |f b - g b| := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert b S hb ih =>
    have hfS : ∀ b' ∈ S, 0 ≤ f b' ∧ f b' ≤ 1 :=
      fun b' hb' => hf b' (Finset.mem_insert_of_mem hb')
    have hgS : ∀ b' ∈ S, 0 ≤ g b' ∧ g b' ≤ 1 :=
      fun b' hb' => hg b' (Finset.mem_insert_of_mem hb')
    have ih' := ih hfS hgS
    have hfb := hf b (Finset.mem_insert_self b S)
    have hPg0 : 0 ≤ ∏ b' ∈ S, g b' := Finset.prod_nonneg (fun b' hb' => (hgS b' hb').1)
    have hPg1 : ∏ b' ∈ S, g b' ≤ 1 :=
      Finset.prod_le_one (fun b' hb' => (hgS b' hb').1) (fun b' hb' => (hgS b' hb').2)
    rw [Finset.prod_insert hb, Finset.prod_insert hb, Finset.sum_insert hb]
    have hdecomp : f b * ∏ b' ∈ S, f b' - g b * ∏ b' ∈ S, g b' =
        f b * (∏ b' ∈ S, f b' - ∏ b' ∈ S, g b') + (f b - g b) * ∏ b' ∈ S, g b' := by ring
    rw [hdecomp]
    have h1 : |f b * (∏ b' ∈ S, f b' - ∏ b' ∈ S, g b')| ≤
        |∏ b' ∈ S, f b' - ∏ b' ∈ S, g b'| := by
      rw [abs_mul, abs_of_nonneg hfb.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hfb.2
    have h2 : |(f b - g b) * ∏ b' ∈ S, g b'| ≤ |f b - g b| := by
      rw [abs_mul, abs_of_nonneg hPg0]
      exact mul_le_of_le_one_right (abs_nonneg _) hPg1
    have h3 := abs_add_le (f b * (∏ b' ∈ S, f b' - ∏ b' ∈ S, g b'))
      ((f b - g b) * ∏ b' ∈ S, g b')
    linarith

/-- Functions that are determined by disjoint sets of coordinates are uncorrelated. -/
lemma avg_mul_of_disjoint {ι α : Type*} [DecidableEq ι] [Fintype ι] [Fintype α] [Nonempty α]
    (F G : (ι → α) → ℝ) (VA VB : Finset ι) (hd : Disjoint VA VB)
    (hF : ∀ ω ω', (∀ i ∈ VA, ω i = ω' i) → F ω = F ω')
    (hG : ∀ ω ω', (∀ i ∈ VB, ω i = ω' i) → G ω = G ω') :
    avg (fun ω => F ω * G ω) = avg F * avg G := by
  have hN : (Fintype.card (ι → α) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h : ∑ ω' : ι → α, ∑ ω : ι → α, F (mix VA ω' ω) * G (mix VA ω' ω) =
      Fintype.card (ι → α) * ∑ ρ, F ρ * G ρ := sum_sum_mix VA (fun ρ => F ρ * G ρ)
  have h2 : ∑ ω' : ι → α, ∑ ω : ι → α, F (mix VA ω' ω) * G (mix VA ω' ω) =
      (∑ ω, F ω) * ∑ ω, G ω := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun ω' _ => Finset.sum_congr rfl (fun ω _ => ?_))
    rw [hF (mix VA ω' ω) ω' (fun i hi => mix_apply_of_mem hi _ _),
      hG (mix VA ω' ω) ω
        (fun i hi => mix_apply_of_not_mem (fun h => Finset.disjoint_left.mp hd h hi) _ _)]
  rw [h2] at h
  simp only [avg]
  rw [div_mul_div_comm, h, mul_div_mul_left _ _ hN]

variable {m k : ℕ}

lemma rho_eq_sum (k : ℕ) (φ : (Fin m → Bool) → Fin (2 ^ m)) (a : Fin m → Bool)
    (D : Finset (Fin (2 ^ m))) :
    rho k φ a D =
      (∑ t : Fin k → Bool, if φ (shift t a) ∈ D then (1 : ℝ) else 0) / 2 ^ k := by
  unfold rho
  congr 1
  simp

lemma rho_nonneg (k : ℕ) (φ : (Fin m → Bool) → Fin (2 ^ m)) (a : Fin m → Bool)
    (D : Finset (Fin (2 ^ m))) : 0 ≤ rho k φ a D := by
  unfold rho
  positivity

lemma rho_le_one (k : ℕ) (φ : (Fin m → Bool) → Fin (2 ^ m)) (a : Fin m → Bool)
    (D : Finset (Fin (2 ^ m))) : rho k φ a D ≤ 1 := by
  unfold rho
  rw [div_le_one (by positivity)]
  have h : (Finset.univ.filter (fun t : Fin k → Bool => φ (shift t a) ∈ D)).card ≤
      Fintype.card (Fin k → Bool) := Finset.card_le_univ _
  have hc : Fintype.card (Fin k → Bool) = 2 ^ k := by simp
  rw [hc] at h
  exact_mod_cast h

lemma rho_union (k : ℕ) (φ : (Fin m → Bool) → Fin (2 ^ m)) (a : Fin m → Bool)
    (D D' : Finset (Fin (2 ^ m))) :
    rho k φ a (D ∪ D') = rho k φ a D + rho k φ a D' - rho k φ a (D ∩ D') := by
  simp only [rho_eq_sum]
  rw [← add_div, ← sub_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun t _ => ?_)
  by_cases h1 : φ (shift t a) ∈ D <;> by_cases h2 : φ (shift t a) ∈ D' <;> simp [h1, h2]

lemma mem_nbY {H : Finset (Fin (2 ^ m) × Fin (2 ^ m))} {x y : Fin (2 ^ m)} :
    x ∈ nbY H y ↔ (x, y) ∈ H := by
  simp [nbY]

lemma candProb_nonneg (k : ℕ) (φ : (Fin m → Bool) → Fin (2 ^ m))
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (w : Fin m → Bool) (y : Fin (2 ^ m)) :
    0 ≤ candProb k φ H w y :=
  Finset.prod_nonneg (fun a _ => by linarith [rho_le_one k φ a (nbY H y)])

lemma candProb_le_one (k : ℕ) (φ : (Fin m → Bool) → Fin (2 ^ m))
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (w : Fin m → Bool) (y : Fin (2 ^ m)) :
    candProb k φ H w y ≤ 1 :=
  Finset.prod_le_one (fun a _ => by linarith [rho_le_one k φ a (nbY H y)])
    (fun a _ => by linarith [rho_nonneg k φ a (nbY H y)])

/-- The probability that both `y` and `y'` are candidates of `w`. -/
lemma card_filter_mem_cand₂ (hk : 3 * k ≤ m) (φ : (Fin m → Bool) → Fin (2 ^ m))
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (w : Fin m → Bool) (y y' : Fin (2 ^ m)) :
    (((Finset.univ : Finset ((Fin m → Bool) → (Fin k → Bool))).filter
      (fun τ => y ∈ cand hk φ H τ w ∧ y' ∈ cand hk φ H τ w)).card : ℝ) =
      Fintype.card ((Fin m → Bool) → (Fin k → Bool)) *
        ∏ a ∈ nbhd w, (1 - rho k φ a (nbY H y ∪ nbY H y')) := by
  refine Eq.trans
    (congrArg (fun F : Finset ((Fin m → Bool) → (Fin k → Bool)) => (F.card : ℝ)) ?_)
    (card_avoid_nbhd hk φ w (nbY H y ∪ nbY H y'))
  ext τ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mem_cand, mem_cand]
  constructor
  · rintro ⟨h1, h2⟩ a ha hmem
    rcases Finset.mem_union.mp hmem with h | h
    · exact h1 a ha (mem_nbY.mp h)
    · exact h2 a ha (mem_nbY.mp h)
  · intro h
    exact ⟨fun a ha hH => h a ha (Finset.mem_union_left _ (mem_nbY.mpr hH)),
      fun a ha hH => h a ha (Finset.mem_union_right _ (mem_nbY.mpr hH))⟩

/-- The centred indicator of the event that `y` is a candidate of `w`. -/
noncomputable def xi (hk : 3 * k ≤ m) (φ : (Fin m → Bool) → Fin (2 ^ m))
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (τ : (Fin m → Bool) → (Fin k → Bool))
    (w : Fin m → Bool) (y : Fin (2 ^ m)) : ℝ :=
  (if y ∈ cand hk φ H τ w then (1 : ℝ) else 0) - candProb k φ H w y

lemma abs_xi_le_one (hk : 3 * k ≤ m) (φ : (Fin m → Bool) → Fin (2 ^ m))
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (τ : (Fin m → Bool) → (Fin k → Bool))
    (w : Fin m → Bool) (y : Fin (2 ^ m)) : |xi hk φ H τ w y| ≤ 1 := by
  have h0 := candProb_nonneg k φ H w y
  have h1 := candProb_le_one k φ H w y
  unfold xi
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

/-- The centred indicators of `w` depend only on the translations of the blocks that meet the
closed neighbourhood of `w`. -/
lemma xi_congr (hk : 3 * k ≤ m) (φ : (Fin m → Bool) → Fin (2 ^ m))
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) {τ τ' : (Fin m → Bool) → (Fin k → Bool)}
    (w : Fin m → Bool) (y : Fin (2 ^ m)) (h : ∀ r ∈ (nbhd w).image (rep hk), τ r = τ' r) :
    xi hk φ H τ w y = xi hk φ H τ' w y := by
  unfold xi
  rw [cand_congr hk φ H w h]

/-- The covariance of the events that `y` and `y'` are candidates of `w`. -/
lemma avg_xi_mul (hk : 3 * k ≤ m) (φ : (Fin m → Bool) → Fin (2 ^ m))
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (w : Fin m → Bool) (y y' : Fin (2 ^ m)) :
    avg (fun τ : (Fin m → Bool) → (Fin k → Bool) => xi hk φ H τ w y * xi hk φ H τ w y') =
      ∏ a ∈ nbhd w, (1 - rho k φ a (nbY H y ∪ nbY H y')) -
        candProb k φ H w y * candProb k φ H w y' := by
  have hN : (Fintype.card ((Fin m → Bool) → (Fin k → Bool)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  obtain ⟨I, hI⟩ : ∃ I : ((Fin m → Bool) → (Fin k → Bool)) → ℝ,
      ∀ τ, I τ = if y ∈ cand hk φ H τ w then (1 : ℝ) else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨I', hI'⟩ : ∃ I' : ((Fin m → Bool) → (Fin k → Bool)) → ℝ,
      ∀ τ, I' τ = if y' ∈ cand hk φ H τ w then (1 : ℝ) else 0 := ⟨_, fun _ => rfl⟩
  have h1 : ∑ τ, I τ = Fintype.card ((Fin m → Bool) → (Fin k → Bool)) * candProb k φ H w y := by
    rw [← card_filter_mem_cand hk φ H w y]
    simp only [hI]
    simp
  have h1' : ∑ τ, I' τ =
      Fintype.card ((Fin m → Bool) → (Fin k → Bool)) * candProb k φ H w y' := by
    rw [← card_filter_mem_cand hk φ H w y']
    simp only [hI']
    simp
  have h2 : ∑ τ, I τ * I' τ = Fintype.card ((Fin m → Bool) → (Fin k → Bool)) *
      ∏ a ∈ nbhd w, (1 - rho k φ a (nbY H y ∪ nbY H y')) := by
    rw [← card_filter_mem_cand₂ hk φ H w y y', Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [hI, hI']
    by_cases hy : y ∈ cand hk φ H τ w <;> by_cases hy' : y' ∈ cand hk φ H τ w <;>
      simp [hy, hy']
  have hexp : ∀ τ : (Fin m → Bool) → (Fin k → Bool),
      xi hk φ H τ w y * xi hk φ H τ w y' =
        I τ * I' τ - candProb k φ H w y' * I τ - candProb k φ H w y * I' τ +
          candProb k φ H w y * candProb k φ H w y' := by
    intro τ
    rw [xi, xi, hI, hI']
    ring
  simp only [avg]
  rw [Finset.sum_congr rfl (fun τ _ => hexp τ), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h1',
    h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- The covariance at one place is small: it is bounded by the codegree terms and `θ ^ 2`. -/
lemma abs_avg_xi_mul_le (hk : 3 * k ≤ m) (φ : (Fin m → Bool) → Fin (2 ^ m))
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (θ : ℝ) (hθ0 : 0 ≤ θ)
    (hreg : ∀ a y, rho k φ a (nbY H y) ≤ θ) (w : Fin m → Bool) (y y' : Fin (2 ^ m)) :
    |avg (fun τ : (Fin m → Bool) → (Fin k → Bool) => xi hk φ H τ w y * xi hk φ H τ w y')| ≤
      ∑ a ∈ nbhd w, (rho k φ a (nbY H y ∩ nbY H y') + θ ^ 2) := by
  rw [avg_xi_mul, candProb, candProb, ← Finset.prod_mul_distrib]
  refine le_trans (abs_prod_sub_prod_le (nbhd w) _ _ ?_ ?_) ?_
  · intro a _
    exact ⟨by linarith [rho_le_one k φ a (nbY H y ∪ nbY H y')],
      by linarith [rho_nonneg k φ a (nbY H y ∪ nbY H y')]⟩
  · intro a _
    have h1 := rho_nonneg k φ a (nbY H y)
    have h2 := rho_le_one k φ a (nbY H y)
    have h1' := rho_nonneg k φ a (nbY H y')
    have h2' := rho_le_one k φ a (nbY H y')
    constructor
    · exact mul_nonneg (by linarith) (by linarith)
    · nlinarith [mul_nonneg h1 h1']
  · refine Finset.sum_le_sum (fun a _ => ?_)
    rw [rho_union]
    have hu := hreg a y
    have hu' := hreg a y'
    have h0 := rho_nonneg k φ a (nbY H y)
    have h0' := rho_nonneg k φ a (nbY H y')
    have hv := rho_nonneg k φ a (nbY H y ∩ nbY H y')
    have hprod : rho k φ a (nbY H y) * rho k φ a (nbY H y') ≤ θ * θ :=
      mul_le_mul hu hu' h0' hθ0
    have hprod0 : 0 ≤ rho k φ a (nbY H y) * rho k φ a (nbY H y') := mul_nonneg h0 h0'
    rw [abs_le]
    constructor <;> nlinarith

/-- For a fixed point `a`, the codegree terms sum to at most `Δ ^ 2`. -/
lemma sum_rho_inter_le (φ : (Fin m → Bool) → Fin (2 ^ m))
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (Δ : ℝ)
    (hdegX : ∀ x, ((Finset.univ.filter (fun y => (x, y) ∈ H)).card : ℝ) ≤ Δ)
    (a : Fin m → Bool) :
    ∑ y, ∑ y' ∈ (Finset.univ : Finset (Fin (2 ^ m))).erase y,
      rho k φ a (nbY H y ∩ nbY H y') ≤ Δ ^ 2 := by
  obtain ⟨I, hI⟩ : ∃ I : (Fin k → Bool) → Fin (2 ^ m) → ℝ,
      ∀ t y, I t y = if (φ (shift t a), y) ∈ H then (1 : ℝ) else 0 := ⟨_, fun _ _ => rfl⟩
  have hrho : ∀ y y', rho k φ a (nbY H y ∩ nbY H y') =
      (∑ t : Fin k → Bool, I t y * I t y') / 2 ^ k := by
    intro y y'
    rw [rho_eq_sum]
    congr 1
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [hI, hI]
    by_cases h1 : (φ (shift t a), y) ∈ H <;> by_cases h2 : (φ (shift t a), y') ∈ H <;>
      simp [Finset.mem_inter, mem_nbY, h1, h2]
  have hdeg : ∀ t, ∑ y, I t y ≤ Δ := by
    intro t
    refine le_trans (le_of_eq ?_) (hdegX (φ (shift t a)))
    simp only [hI]
    simp
  have hdeg0 : ∀ t, 0 ≤ ∑ y, I t y := by
    intro t
    refine Finset.sum_nonneg (fun y _ => ?_)
    rw [hI]
    split_ifs <;> norm_num
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  calc ∑ y, ∑ y' ∈ (Finset.univ : Finset (Fin (2 ^ m))).erase y,
        rho k φ a (nbY H y ∩ nbY H y')
      ≤ ∑ y, ∑ y', rho k φ a (nbY H y ∩ nbY H y') := by
        refine Finset.sum_le_sum (fun y _ => ?_)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun y' _ _ => rho_nonneg _ _ _ _)
    _ = (∑ y, ∑ y', ∑ t : Fin k → Bool, I t y * I t y') / 2 ^ k := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun y' _ => hrho y y')
    _ = (∑ t : Fin k → Bool, (∑ y, I t y) ^ 2) / 2 ^ k := by
        congr 1
        calc ∑ y, ∑ y', ∑ t : Fin k → Bool, I t y * I t y'
            = ∑ y, ∑ t : Fin k → Bool, ∑ y', I t y * I t y' :=
              Finset.sum_congr rfl (fun y _ => Finset.sum_comm)
          _ = ∑ t : Fin k → Bool, ∑ y, ∑ y', I t y * I t y' := Finset.sum_comm
          _ = ∑ t : Fin k → Bool, (∑ y, I t y) ^ 2 :=
              Finset.sum_congr rfl (fun t _ => by rw [sq, Finset.sum_mul_sum])
    _ ≤ (∑ _t : Fin k → Bool, Δ ^ 2) / 2 ^ k := by
        apply div_le_div_of_nonneg_right _ hpos.le
        exact Finset.sum_le_sum (fun t _ => pow_le_pow_left₀ (hdeg0 t) (hdeg t) 2)
    _ = Δ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hc : (Fintype.card (Fin k → Bool) : ℝ) = 2 ^ k := by simp
        rw [hc]
        field_simp

end Covariance

/- ### The second moment: the global quantity -/

section SecondMoment

/-- The average of a finite sum is the sum of the averages. -/
lemma avg_sum {Ω β : Type*} [Fintype Ω] (S : Finset β) (f : β → Ω → ℝ) :
    avg (fun ω => ∑ b ∈ S, f b ω) = ∑ b ∈ S, avg (f b) := by
  simp only [avg]
  rw [Finset.sum_comm, Finset.sum_div]

/-- If the average of `X ^ 2` is at most `lam ^ 2`, the average of `|X|` is at most `lam`. -/
lemma avg_abs_le_of_avg_sq_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] (X : Ω → ℝ) (lam : ℝ)
    (hlam : 0 < lam) (h : avg (fun ω => X ω ^ 2) ≤ lam ^ 2) :
    avg (fun ω => |X ω|) ≤ lam := by
  have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hpt : ∀ ω, |X ω| ≤ (X ω ^ 2 + lam ^ 2) / (2 * lam) := by
    intro ω
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|X ω| - lam), sq_abs (X ω)]
  have hsum : avg (fun ω => (X ω ^ 2 + lam ^ 2) / (2 * lam)) =
      (avg (fun ω => X ω ^ 2) + lam ^ 2) / (2 * lam) := by
    simp only [avg]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp
  calc avg (fun ω => |X ω|) ≤ avg (fun ω => (X ω ^ 2 + lam ^ 2) / (2 * lam)) := avg_le_avg hpt
    _ = (avg (fun ω => X ω ^ 2) + lam ^ 2) / (2 * lam) := hsum
    _ ≤ (lam ^ 2 + lam ^ 2) / (2 * lam) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith
    _ = lam := by
        field_simp
        ring

variable {m k : ℕ}

/-- The number of the places whose candidates depend on a block that matters for `w`,
including `w` itself. -/
lemma card_not_disjoint_le (hk : 3 * k ≤ m) (w : Fin m → Bool) :
    ((Finset.univ : Finset (Fin m → Bool)).filter
      (fun w' => ¬ Disjoint ((nbhd w).image (rep hk)) ((nbhd w').image (rep hk)))).card ≤
      (m + 1) * (2 ^ k * (m + 1)) + 1 := by
  have hsub : (Finset.univ : Finset (Fin m → Bool)).filter
      (fun w' => ¬ Disjoint ((nbhd w).image (rep hk)) ((nbhd w').image (rep hk))) ⊆
      insert w ((Finset.univ : Finset (Fin m → Bool)).filter
        (fun w' => w' ≠ w ∧
          ¬ Disjoint ((nbhd w).image (rep hk)) ((nbhd w').image (rep hk)))) := by
    intro w' hw'
    rw [Finset.mem_filter] at hw'
    rw [Finset.mem_insert, Finset.mem_filter]
    by_cases h : w' = w
    · left
      exact h
    · right
      exact ⟨Finset.mem_univ _, h, hw'.2⟩
  calc ((Finset.univ : Finset (Fin m → Bool)).filter
        (fun w' => ¬ Disjoint ((nbhd w).image (rep hk)) ((nbhd w').image (rep hk)))).card
      ≤ (insert w ((Finset.univ : Finset (Fin m → Bool)).filter
          (fun w' => w' ≠ w ∧
            ¬ Disjoint ((nbhd w).image (rep hk)) ((nbhd w').image (rep hk))))).card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.univ : Finset (Fin m → Bool)).filter
          (fun w' => w' ≠ w ∧
            ¬ Disjoint ((nbhd w).image (rep hk)) ((nbhd w').image (rep hk)))).card + 1 :=
        Finset.card_insert_le _ _
    _ ≤ (m + 1) * (2 ^ k * (m + 1)) + 1 := Nat.add_le_add_right (card_dependent_le hk w) 1

/-- The second moment of `∑ w, ξ w y * ξ w y'`: the square of the sum of the covariances plus
the number of the dependent pairs of places. -/
lemma avg_sq_sum_xi_le (hk : 3 * k ≤ m) (φ : (Fin m → Bool) → Fin (2 ^ m))
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (y y' : Fin (2 ^ m)) :
    avg (fun τ : (Fin m → Bool) → (Fin k → Bool) =>
        (∑ w, xi hk φ H τ w y * xi hk φ H τ w y') ^ 2) ≤
      (∑ w, |avg (fun τ : (Fin m → Bool) → (Fin k → Bool) =>
        xi hk φ H τ w y * xi hk φ H τ w y')|) ^ 2 +
        (2 : ℝ) ^ m * (((m : ℝ) + 1) * ((2 : ℝ) ^ k * ((m : ℝ) + 1)) + 1) := by
  obtain ⟨Z, hZ⟩ : ∃ Z : (Fin m → Bool) → ((Fin m → Bool) → (Fin k → Bool)) → ℝ,
      ∀ w, Z w = fun τ => xi hk φ H τ w y * xi hk φ H τ w y' := ⟨_, fun _ => rfl⟩
  have hZabs : ∀ w τ, |Z w τ| ≤ 1 := by
    intro w τ
    rw [hZ]
    show |xi hk φ H τ w y * xi hk φ H τ w y'| ≤ 1
    rw [abs_mul]
    exact mul_le_one₀ (abs_xi_le_one hk φ H τ w y) (abs_nonneg _) (abs_xi_le_one hk φ H τ w y')
  have hZdet : ∀ w τ τ', (∀ r ∈ (nbhd w).image (rep hk), τ r = τ' r) → Z w τ = Z w τ' := by
    intro w τ τ' h
    rw [hZ]
    show xi hk φ H τ w y * xi hk φ H τ w y' = xi hk φ H τ' w y * xi hk φ H τ' w y'
    rw [xi_congr hk φ H w y h, xi_congr hk φ H w y' h]
  -- the statement in terms of `Z`
  have key : avg (fun τ => (∑ w, Z w τ) ^ 2) ≤ (∑ w, |avg (Z w)|) ^ 2 +
      (2 : ℝ) ^ m * (((m : ℝ) + 1) * ((2 : ℝ) ^ k * ((m : ℝ) + 1)) + 1) := by
    have hexp : avg (fun τ => (∑ w, Z w τ) ^ 2) =
        ∑ w, ∑ w', avg (fun τ => Z w τ * Z w' τ) := by
      have h1 : (fun τ : (Fin m → Bool) → (Fin k → Bool) => (∑ w, Z w τ) ^ 2) =
          fun τ => ∑ w, ∑ w', Z w τ * Z w' τ := by
        funext τ
        rw [sq, Finset.sum_mul_sum]
      rw [h1, avg_sum]
      exact Finset.sum_congr rfl (fun w _ => avg_sum _ _)
    have hterm : ∀ w w', avg (fun τ => Z w τ * Z w' τ) ≤ |avg (Z w)| * |avg (Z w')| +
        (if Disjoint ((nbhd w).image (rep hk)) ((nbhd w').image (rep hk)) then (0 : ℝ)
          else 1) := by
      intro w w'
      split_ifs with hd
      · rw [avg_mul_of_disjoint (Z w) (Z w') _ _ hd (hZdet w) (hZdet w'), add_zero, ← abs_mul]
        exact le_abs_self _
      · have h1 : avg (fun τ => Z w τ * Z w' τ) ≤ 1 := by
          apply avg_le_of_le
          intro τ
          calc Z w τ * Z w' τ ≤ |Z w τ * Z w' τ| := le_abs_self _
            _ = |Z w τ| * |Z w' τ| := abs_mul _ _
            _ ≤ 1 := mul_le_one₀ (hZabs w τ) (abs_nonneg _) (hZabs w' τ)
        have h2 : 0 ≤ |avg (Z w)| * |avg (Z w')| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
        linarith
    have hinner : ∀ w : Fin m → Bool,
        ∑ w' : Fin m → Bool,
          (if Disjoint ((nbhd w).image (rep hk)) ((nbhd w').image (rep hk)) then (0 : ℝ)
            else 1) ≤ ((m : ℝ) + 1) * ((2 : ℝ) ^ k * ((m : ℝ) + 1)) + 1 := by
      intro w
      have h := card_not_disjoint_le hk w
      have h2 : ∑ w' : Fin m → Bool,
          (if Disjoint ((nbhd w).image (rep hk)) ((nbhd w').image (rep hk)) then (0 : ℝ)
            else 1) = (((Finset.univ : Finset (Fin m → Bool)).filter
          (fun w' => ¬ Disjoint ((nbhd w).image (rep hk)) ((nbhd w').image (rep hk)))).card : ℝ) := by
        rw [Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl (fun w' _ => ?_)
        split_ifs <;> simp_all
      rw [h2]
      exact_mod_cast h
    rw [hexp]
    calc ∑ w, ∑ w', avg (fun τ => Z w τ * Z w' τ)
        ≤ ∑ w, ∑ w', (|avg (Z w)| * |avg (Z w')| +
            (if Disjoint ((nbhd w).image (rep hk)) ((nbhd w').image (rep hk)) then (0 : ℝ)
              else 1)) :=
          Finset.sum_le_sum (fun w _ => Finset.sum_le_sum (fun w' _ => hterm w w'))
      _ = (∑ w, |avg (Z w)|) ^ 2 + ∑ w : Fin m → Bool, ∑ w' : Fin m → Bool,
            (if Disjoint ((nbhd w).image (rep hk)) ((nbhd w').image (rep hk)) then (0 : ℝ)
              else 1) := by
          rw [sq, Finset.sum_mul_sum]
          simp only [Finset.sum_add_distrib]
      _ ≤ (∑ w, |avg (Z w)|) ^ 2 + ∑ _w : Fin m → Bool,
            (((m : ℝ) + 1) * ((2 : ℝ) ^ k * ((m : ℝ) + 1)) + 1) := by
          have := Finset.sum_le_sum (fun w (_ : w ∈ (Finset.univ : Finset (Fin m → Bool))) =>
            hinner w)
          linarith
      _ = (∑ w, |avg (Z w)|) ^ 2 +
            (2 : ℝ) ^ m * (((m : ℝ) + 1) * ((2 : ℝ) ^ k * ((m : ℝ) + 1)) + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hc : (Fintype.card (Fin m → Bool) : ℝ) = 2 ^ m := by simp
          rw [hc]
  simpa only [hZ] using key

/-- The average of `|∑ w, ξ w y * ξ w y'|`. -/
lemma avg_abs_sum_xi_le (hk : 3 * k ≤ m) (φ : (Fin m → Bool) → Fin (2 ^ m))
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (y y' : Fin (2 ^ m)) (b : ℝ) (hb : 0 < b)
    (hb2 : (2 : ℝ) ^ m * (((m : ℝ) + 1) * ((2 : ℝ) ^ k * ((m : ℝ) + 1)) + 1) ≤ b ^ 2) :
    avg (fun τ : (Fin m → Bool) → (Fin k → Bool) =>
        |∑ w, xi hk φ H τ w y * xi hk φ H τ w y'|) ≤
      (∑ w, |avg (fun τ : (Fin m → Bool) → (Fin k → Bool) =>
        xi hk φ H τ w y * xi hk φ H τ w y')|) + b := by
  have hA : 0 ≤ ∑ w, |avg (fun τ : (Fin m → Bool) → (Fin k → Bool) =>
      xi hk φ H τ w y * xi hk φ H τ w y')| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  apply avg_abs_le_of_avg_sq_le _ _ (by linarith)
  refine le_trans (avg_sq_sum_xi_le hk φ H y y') ?_
  nlinarith [mul_nonneg hA hb.le]

/-- The global second-moment quantity of `exists_matching_of_second_moment`. -/
noncomputable def secondMoment (hk : 3 * k ≤ m) (φ : (Fin m → Bool) → Fin (2 ^ m))
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (τ : (Fin m → Bool) → (Fin k → Bool)) : ℝ :=
  ∑ y, ∑ y' ∈ (Finset.univ : Finset (Fin (2 ^ m))).erase y,
    |∑ w, xi hk φ H τ w y * xi hk φ H τ w y'|

/-- **The expected second moment is small.** -/
theorem avg_secondMoment_le (hk : 3 * k ≤ m) (φ : (Fin m → Bool) → Fin (2 ^ m))
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (θ Δ b : ℝ) (hθ0 : 0 ≤ θ)
    (hreg : ∀ a y, rho k φ a (nbY H y) ≤ θ)
    (hdegX : ∀ x, ((Finset.univ.filter (fun y => (x, y) ∈ H)).card : ℝ) ≤ Δ) (hb : 0 < b)
    (hb2 : (2 : ℝ) ^ m * (((m : ℝ) + 1) * ((2 : ℝ) ^ k * ((m : ℝ) + 1)) + 1) ≤ b ^ 2) :
    avg (secondMoment hk φ H) ≤
      (2 : ℝ) ^ m * (((m : ℝ) + 1) * (Δ ^ 2 + (2 : ℝ) ^ m * (2 : ℝ) ^ m * θ ^ 2)) +
        (2 : ℝ) ^ m * (2 : ℝ) ^ m * b := by
  obtain ⟨c, hc⟩ : ∃ c : Fin (2 ^ m) → Fin (2 ^ m) → (Fin m → Bool) → ℝ,
      ∀ y y' w, c y y' w = |avg (fun τ : (Fin m → Bool) → (Fin k → Bool) =>
        xi hk φ H τ w y * xi hk φ H τ w y')| := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin (2 ^ m) → Fin (2 ^ m) → (Fin m → Bool) → ℝ,
      ∀ y y' a, g y y' a = rho k φ a (nbY H y ∩ nbY H y') + θ ^ 2 := ⟨_, fun _ _ _ => rfl⟩
  have hcg : ∀ y y' w, c y y' w ≤ ∑ a ∈ nbhd w, g y y' a := by
    intro y y' w
    rw [hc]
    simp only [hg]
    exact abs_avg_xi_mul_le hk φ H θ hθ0 hreg w y y'
  have hcardY : (Fintype.card (Fin (2 ^ m)) : ℝ) = 2 ^ m := by simp
  have hcardW : (Fintype.card (Fin m → Bool) : ℝ) = 2 ^ m := by simp
  -- the sum of `g` over the pairs, for a fixed point `a`
  have hgsum : ∀ a : Fin m → Bool,
      ∑ y, ∑ y' ∈ (Finset.univ : Finset (Fin (2 ^ m))).erase y, g y y' a ≤
        Δ ^ 2 + (2 : ℝ) ^ m * (2 : ℝ) ^ m * θ ^ 2 := by
    intro a
    simp only [hg, Finset.sum_add_distrib]
    have h1 := sum_rho_inter_le (k := k) φ H Δ hdegX a
    have h2 : ∑ y : Fin (2 ^ m), ∑ _y' ∈ (Finset.univ : Finset (Fin (2 ^ m))).erase y, θ ^ 2 ≤
        (2 : ℝ) ^ m * (2 : ℝ) ^ m * θ ^ 2 := by
      calc ∑ y : Fin (2 ^ m), ∑ _y' ∈ (Finset.univ : Finset (Fin (2 ^ m))).erase y, θ ^ 2
          ≤ ∑ _y : Fin (2 ^ m), (2 : ℝ) ^ m * θ ^ 2 := by
            refine Finset.sum_le_sum (fun y _ => ?_)
            rw [Finset.sum_const, nsmul_eq_mul]
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg θ)
            rw [← hcardY]
            exact_mod_cast (Finset.card_erase_le).trans (Finset.card_le_univ _)
        _ = (2 : ℝ) ^ m * (2 : ℝ) ^ m * θ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardY]
            ring
    linarith
  have hgnn : 0 ≤ Δ ^ 2 + (2 : ℝ) ^ m * (2 : ℝ) ^ m * θ ^ 2 := by positivity
  -- reorder the sums
  have hreorder : ∑ y, ∑ y' ∈ (Finset.univ : Finset (Fin (2 ^ m))).erase y,
      ∑ w : Fin m → Bool, ∑ a ∈ nbhd w, g y y' a =
      ∑ w : Fin m → Bool, ∑ a ∈ nbhd w,
        ∑ y, ∑ y' ∈ (Finset.univ : Finset (Fin (2 ^ m))).erase y, g y y' a := by
    calc ∑ y, ∑ y' ∈ (Finset.univ : Finset (Fin (2 ^ m))).erase y,
          ∑ w : Fin m → Bool, ∑ a ∈ nbhd w, g y y' a
        = ∑ y, ∑ w : Fin m → Bool, ∑ y' ∈ (Finset.univ : Finset (Fin (2 ^ m))).erase y,
            ∑ a ∈ nbhd w, g y y' a :=
          Finset.sum_congr rfl (fun y _ => Finset.sum_comm)
      _ = ∑ w : Fin m → Bool, ∑ y, ∑ y' ∈ (Finset.univ : Finset (Fin (2 ^ m))).erase y,
            ∑ a ∈ nbhd w, g y y' a := Finset.sum_comm
      _ = ∑ w : Fin m → Bool, ∑ y, ∑ a ∈ nbhd w,
            ∑ y' ∈ (Finset.univ : Finset (Fin (2 ^ m))).erase y, g y y' a :=
          Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun y _ => Finset.sum_comm))
      _ = ∑ w : Fin m → Bool, ∑ a ∈ nbhd w,
            ∑ y, ∑ y' ∈ (Finset.univ : Finset (Fin (2 ^ m))).erase y, g y y' a :=
          Finset.sum_congr rfl (fun w _ => Finset.sum_comm)
  have hAsum : ∑ y, ∑ y' ∈ (Finset.univ : Finset (Fin (2 ^ m))).erase y,
      ∑ w : Fin m → Bool, c y y' w ≤
      (2 : ℝ) ^ m * (((m : ℝ) + 1) * (Δ ^ 2 + (2 : ℝ) ^ m * (2 : ℝ) ^ m * θ ^ 2)) := by
    calc ∑ y, ∑ y' ∈ (Finset.univ : Finset (Fin (2 ^ m))).erase y,
          ∑ w : Fin m → Bool, c y y' w
        ≤ ∑ y, ∑ y' ∈ (Finset.univ : Finset (Fin (2 ^ m))).erase y,
            ∑ w : Fin m → Bool, ∑ a ∈ nbhd w, g y y' a :=
          Finset.sum_le_sum (fun y _ => Finset.sum_le_sum (fun y' _ =>
            Finset.sum_le_sum (fun w _ => hcg y y' w)))
      _ = ∑ w : Fin m → Bool, ∑ a ∈ nbhd w,
            ∑ y, ∑ y' ∈ (Finset.univ : Finset (Fin (2 ^ m))).erase y, g y y' a := hreorder
      _ ≤ ∑ w : Fin m → Bool, ∑ _a ∈ nbhd w,
            (Δ ^ 2 + (2 : ℝ) ^ m * (2 : ℝ) ^ m * θ ^ 2) :=
          Finset.sum_le_sum (fun w _ => Finset.sum_le_sum (fun a _ => hgsum a))
      _ ≤ ∑ _w : Fin m → Bool,
            ((m : ℝ) + 1) * (Δ ^ 2 + (2 : ℝ) ^ m * (2 : ℝ) ^ m * θ ^ 2) := by
          refine Finset.sum_le_sum (fun w _ => ?_)
          rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hgnn
          exact_mod_cast card_nbhd_le w
      _ = (2 : ℝ) ^ m * (((m : ℝ) + 1) * (Δ ^ 2 + (2 : ℝ) ^ m * (2 : ℝ) ^ m * θ ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardW]
  have hbsum : ∑ y : Fin (2 ^ m), ∑ _y' ∈ (Finset.univ : Finset (Fin (2 ^ m))).erase y, b ≤
      (2 : ℝ) ^ m * (2 : ℝ) ^ m * b := by
    calc ∑ y : Fin (2 ^ m), ∑ _y' ∈ (Finset.univ : Finset (Fin (2 ^ m))).erase y, b
        ≤ ∑ _y : Fin (2 ^ m), (2 : ℝ) ^ m * b := by
          refine Finset.sum_le_sum (fun y _ => ?_)
          rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hb.le
          rw [← hcardY]
          exact_mod_cast (Finset.card_erase_le).trans (Finset.card_le_univ _)
      _ = (2 : ℝ) ^ m * (2 : ℝ) ^ m * b := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardY]
          ring
  -- the average of the second moment
  have havg : avg (secondMoment hk φ H) =
      ∑ y, ∑ y' ∈ (Finset.univ : Finset (Fin (2 ^ m))).erase y,
        avg (fun τ : (Fin m → Bool) → (Fin k → Bool) =>
          |∑ w, xi hk φ H τ w y * xi hk φ H τ w y'|) := by
    have h1 : secondMoment hk φ H = fun τ => ∑ y,
        ∑ y' ∈ (Finset.univ : Finset (Fin (2 ^ m))).erase y,
          |∑ w, xi hk φ H τ w y * xi hk φ H τ w y'| := by
      funext τ
      rfl
    rw [h1, avg_sum]
    exact Finset.sum_congr rfl (fun y _ => avg_sum _ _)
  rw [havg]
  calc ∑ y, ∑ y' ∈ (Finset.univ : Finset (Fin (2 ^ m))).erase y,
        avg (fun τ : (Fin m → Bool) → (Fin k → Bool) =>
          |∑ w, xi hk φ H τ w y * xi hk φ H τ w y'|)
      ≤ ∑ y, ∑ y' ∈ (Finset.univ : Finset (Fin (2 ^ m))).erase y,
          ((∑ w : Fin m → Bool, c y y' w) + b) := by
        refine Finset.sum_le_sum (fun y _ => Finset.sum_le_sum (fun y' _ => ?_))
        have := avg_abs_sum_xi_le hk φ H y y' b hb hb2
        simpa only [hc] using this
    _ = (∑ y, ∑ y' ∈ (Finset.univ : Finset (Fin (2 ^ m))).erase y,
          ∑ w : Fin m → Bool, c y y' w) +
          ∑ y : Fin (2 ^ m), ∑ _y' ∈ (Finset.univ : Finset (Fin (2 ^ m))).erase y, b := by
        simp only [Finset.sum_add_distrib]
    _ ≤ (2 : ℝ) ^ m * (((m : ℝ) + 1) * (Δ ^ 2 + (2 : ℝ) ^ m * (2 : ℝ) ^ m * θ ^ 2)) +
          (2 : ℝ) ^ m * (2 : ℝ) ^ m * b := add_le_add hAsum hbsum

/-- Changing the translation of one block changes the second moment by a bounded amount. -/
lemma secondMoment_sub_le (hk : 3 * k ≤ m) (φ : (Fin m → Bool) → Fin (2 ^ m))
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (r : Fin m → Bool)
    (τ τ' : (Fin m → Bool) → (Fin k → Bool)) (h : ∀ j, j ≠ r → τ j = τ' j) :
    secondMoment hk φ H τ - secondMoment hk φ H τ' ≤
      (2 : ℝ) ^ m * (2 : ℝ) ^ m * (2 * ((2 : ℝ) ^ k * ((m : ℝ) + 1))) := by
  have hcardY : (Fintype.card (Fin (2 ^ m)) : ℝ) = 2 ^ m := by simp
  have hpair : ∀ y y' : Fin (2 ^ m),
      |∑ w, xi hk φ H τ w y * xi hk φ H τ w y'| - |∑ w, xi hk φ H τ' w y * xi hk φ H τ' w y'| ≤
        2 * ((2 : ℝ) ^ k * ((m : ℝ) + 1)) := by
    intro y y'
    refine le_trans (abs_sub_abs_le_abs_sub _ _) ?_
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ w : Fin m → Bool,
        |xi hk φ H τ w y * xi hk φ H τ w y' - xi hk φ H τ' w y * xi hk φ H τ' w y'| ≤
          if r ∈ (nbhd w).image (rep hk) then (2 : ℝ) else 0 := by
      intro w
      split_ifs with hr
      · have h1 : |xi hk φ H τ w y * xi hk φ H τ w y'| ≤ 1 := by
          rw [abs_mul]
          exact mul_le_one₀ (abs_xi_le_one hk φ H τ w y) (abs_nonneg _)
            (abs_xi_le_one hk φ H τ w y')
        have h2 : |xi hk φ H τ' w y * xi hk φ H τ' w y'| ≤ 1 := by
          rw [abs_mul]
          exact mul_le_one₀ (abs_xi_le_one hk φ H τ' w y) (abs_nonneg _)
            (abs_xi_le_one hk φ H τ' w y')
        have h3 := abs_sub (xi hk φ H τ w y * xi hk φ H τ w y')
          (xi hk φ H τ' w y * xi hk φ H τ' w y')
        linarith
      · have hagree : ∀ r' ∈ (nbhd w).image (rep hk), τ r' = τ' r' :=
          fun r' hr' => h r' (fun hrr => hr (hrr ▸ hr'))
        rw [xi_congr hk φ H w y hagree, xi_congr hk φ H w y' hagree, sub_self, abs_zero]
    calc ∑ w : Fin m → Bool,
          |xi hk φ H τ w y * xi hk φ H τ w y' - xi hk φ H τ' w y * xi hk φ H τ' w y'|
        ≤ ∑ w : Fin m → Bool, (if r ∈ (nbhd w).image (rep hk) then (2 : ℝ) else 0) :=
          Finset.sum_le_sum (fun w _ => hterm w)
      _ = 2 * (((Finset.univ : Finset (Fin m → Bool)).filter
            (fun w => r ∈ (nbhd w).image (rep hk))).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ 2 * ((2 : ℝ) ^ k * ((m : ℝ) + 1)) := by
          have hcard := card_places_near_block_le hk r
          have hcard' : (((Finset.univ : Finset (Fin m → Bool)).filter
              (fun w => r ∈ (nbhd w).image (rep hk))).card : ℝ) ≤
              (2 : ℝ) ^ k * ((m : ℝ) + 1) := by exact_mod_cast hcard
          linarith
  have hc0 : (0 : ℝ) ≤ 2 * ((2 : ℝ) ^ k * ((m : ℝ) + 1)) := by positivity
  unfold secondMoment
  rw [← Finset.sum_sub_distrib]
  calc ∑ y, (∑ y' ∈ (Finset.univ : Finset (Fin (2 ^ m))).erase y,
          |∑ w, xi hk φ H τ w y * xi hk φ H τ w y'| -
        ∑ y' ∈ (Finset.univ : Finset (Fin (2 ^ m))).erase y,
          |∑ w, xi hk φ H τ' w y * xi hk φ H τ' w y'|)
      = ∑ y, ∑ y' ∈ (Finset.univ : Finset (Fin (2 ^ m))).erase y,
          (|∑ w, xi hk φ H τ w y * xi hk φ H τ w y'| -
            |∑ w, xi hk φ H τ' w y * xi hk φ H τ' w y'|) := by
        simp only [Finset.sum_sub_distrib]
    _ ≤ ∑ y : Fin (2 ^ m), ∑ _y' ∈ (Finset.univ : Finset (Fin (2 ^ m))).erase y,
          2 * ((2 : ℝ) ^ k * ((m : ℝ) + 1)) :=
        Finset.sum_le_sum (fun y _ => Finset.sum_le_sum (fun y' _ => hpair y y'))
    _ ≤ ∑ _y : Fin (2 ^ m), (2 : ℝ) ^ m * (2 * ((2 : ℝ) ^ k * ((m : ℝ) + 1))) := by
        refine Finset.sum_le_sum (fun y _ => ?_)
        rw [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ hc0
        rw [← hcardY]
        exact_mod_cast (Finset.card_erase_le).trans (Finset.card_le_univ _)
    _ = (2 : ℝ) ^ m * (2 : ℝ) ^ m * (2 * ((2 : ℝ) ^ k * ((m : ℝ) + 1))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardY]
        ring

/-- **The second moment is concentrated.** -/
theorem card_large_secondMoment_le (hk : 3 * k ≤ m) (φ : (Fin m → Bool) → Fin (2 ^ m))
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (E₀ t : ℝ)
    (hE : avg (secondMoment hk φ H) ≤ E₀) (ht : 0 ≤ t) :
    (((Finset.univ : Finset ((Fin m → Bool) → (Fin k → Bool))).filter
      (fun τ => E₀ + t ≤ secondMoment hk φ H τ)).card : ℝ) ≤
      Fintype.card ((Fin m → Bool) → (Fin k → Bool)) *
        Real.exp (-2 * t ^ 2 / ((2 : ℝ) ^ m *
          ((2 : ℝ) ^ m * (2 : ℝ) ^ m * (2 * ((2 : ℝ) ^ k * ((m : ℝ) + 1)))) ^ 2)) := by
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ,
      c₁ = (2 : ℝ) ^ m * (2 : ℝ) ^ m * (2 * ((2 : ℝ) ^ k * ((m : ℝ) + 1))) := ⟨_, rfl⟩
  have hc₁pos : 0 < c₁ := by
    rw [hc₁]
    positivity
  have hbd : ∀ (r : Fin m → Bool) (τ τ' : (Fin m → Bool) → (Fin k → Bool)),
      (∀ j, j ≠ r → τ j = τ' j) →
        secondMoment hk φ H τ - secondMoment hk φ H τ' ≤ (fun _ : Fin m → Bool => c₁) r := by
    intro r τ τ' h
    show secondMoment hk φ H τ - secondMoment hk φ H τ' ≤ c₁
    rw [hc₁]
    exact secondMoment_sub_le hk φ H r τ τ' h
  have hV : ∑ _r : Fin m → Bool, c₁ ^ 2 = (2 : ℝ) ^ m * c₁ ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : (Fintype.card (Fin m → Bool) : ℝ) = 2 ^ m := by simp
    rw [hc]
  have hVpos : (0 : ℝ) < ∑ _r : Fin m → Bool, c₁ ^ 2 := by
    rw [hV]
    positivity
  have hmc : (((Finset.univ : Finset ((Fin m → Bool) → (Fin k → Bool))).filter
      (fun τ => avg (secondMoment hk φ H) + t ≤ secondMoment hk φ H τ)).card : ℝ) ≤
      Fintype.card ((Fin m → Bool) → (Fin k → Bool)) *
        Real.exp (-2 * t ^ 2 / ((2 : ℝ) ^ m * c₁ ^ 2)) := by
    rw [← hV]
    exact card_ge_le_of_bounded_differences (secondMoment hk φ H)
      (fun _ : Fin m → Bool => c₁) hbd ht hVpos
  rw [← hc₁]
  refine le_trans ?_ hmc
  have hsub : (Finset.univ : Finset ((Fin m → Bool) → (Fin k → Bool))).filter
      (fun τ => E₀ + t ≤ secondMoment hk φ H τ) ⊆
      Finset.univ.filter (fun τ => avg (secondMoment hk φ H) + t ≤ secondMoment hk φ H τ) := by
    intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    linarith
  exact_mod_cast Finset.card_le_card hsub

end SecondMoment

/- ### A regular base labelling -/

section Regular

section Counting

variable {Q X : Type*} [Fintype Q] [Fintype X] [DecidableEq Q] [DecidableEq X]

/-- The bijections that map all points of `K` into `D`. -/
def mapsInto (K : Finset Q) (D : Finset X) : Finset (Q ≃ X) :=
  Finset.univ.filter (fun e => ∀ q ∈ K, e q ∈ D)

lemma mem_mapsInto {K : Finset Q} {D : Finset X} {e : Q ≃ X} :
    e ∈ mapsInto K D ↔ ∀ q ∈ K, e q ∈ D := by
  simp [mapsInto]

/-- One more point must be mapped into `D`: the number of the bijections drops by the factor
`|D| / (|Q| - |K|)` at least. -/
lemma card_mapsInto_insert_mul_le (K : Finset Q) (D : Finset X) {a : Q} (ha : a ∉ K) :
    (mapsInto (insert a K) D).card * (Fintype.card Q - K.card) ≤
      (mapsInto K D).card * D.card := by
  have hcard : ((Finset.univ : Finset Q) \ K).card = Fintype.card Q - K.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ]
  rw [← hcard, ← Finset.card_product, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p => ((Equiv.swap a p.2).trans p.1, p.1 a)) ?_ ?_
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_product, mem_mapsInto, Finset.mem_sdiff] at hp
    obtain ⟨hp1, -, hp2⟩ := hp
    rw [Finset.mem_coe, Finset.mem_product, mem_mapsInto]
    refine ⟨fun q hq => ?_, hp1 a (Finset.mem_insert_self a K)⟩
    have hqa : q ≠ a := fun h => ha (h ▸ hq)
    have hqc : q ≠ p.2 := fun h => hp2 (h ▸ hq)
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hqa hqc]
    exact hp1 q (Finset.mem_insert_of_mem hq)
  · intro p _ p' _ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    have hc : p.2 = p'.2 := by
      have h3 := congrArg (fun e : Q ≃ X => e p.2) h1
      simp only [Equiv.trans_apply, Equiv.swap_apply_right] at h3
      rw [h2] at h3
      have h4 := p'.1.injective h3
      have h5 := congrArg (Equiv.swap a p'.2) h4
      rw [Equiv.swap_apply_left, Equiv.swap_apply_self] at h5
      exact h5.symm
    have he : p.1 = p'.1 := by
      rw [hc] at h1
      ext q
      have h3 := congrArg (fun e : Q ≃ X => e (Equiv.swap a p'.2 q)) h1
      simpa only [Equiv.trans_apply, Equiv.swap_apply_self] using h3
    exact Prod.ext he hc

/-- The proportion of the bijections that map a set `K` into a set of size at most `d` is at
most `(2 * d / |Q|) ^ |K|`, if `K` has at most half of the points. -/
lemma card_mapsInto_le (D : Finset X) (d : ℝ) (hd : (D.card : ℝ) ≤ d) (K : Finset Q)
    (hK : 2 * K.card ≤ Fintype.card Q) :
    ((mapsInto K D).card : ℝ) * ((Fintype.card Q : ℝ) / 2) ^ K.card ≤
      (Fintype.card (Q ≃ X) : ℝ) * d ^ K.card := by
  have hd0 : 0 ≤ d := le_trans (Nat.cast_nonneg _) hd
  induction K using Finset.induction_on with
  | empty =>
    have h : mapsInto (∅ : Finset Q) D = Finset.univ := by
      ext e
      simp [mem_mapsInto]
    simp [h]
  | insert a K ha ih =>
    have hcard : (insert a K).card = K.card + 1 := Finset.card_insert_of_notMem ha
    rw [hcard] at hK ⊢
    have ih' := ih (by omega)
    have hle : K.card ≤ Fintype.card Q := by omega
    have hstep : ((mapsInto (insert a K) D).card : ℝ) * ((Fintype.card Q : ℝ) - K.card) ≤
        ((mapsInto K D).card : ℝ) * D.card := by
      have h := card_mapsInto_insert_mul_le K D ha
      have h' : (((mapsInto (insert a K) D).card * (Fintype.card Q - K.card) : ℕ) : ℝ) ≤
          (((mapsInto K D).card * D.card : ℕ) : ℝ) := by exact_mod_cast h
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle] at h'
      exact h'
    have hhalf : (Fintype.card Q : ℝ) / 2 ≤ (Fintype.card Q : ℝ) - K.card := by
      have h : ((2 * (K.card + 1) : ℕ) : ℝ) ≤ (Fintype.card Q : ℝ) := by exact_mod_cast hK
      push_cast at h
      linarith
    have hM0 : (0 : ℝ) ≤ (Fintype.card Q : ℝ) / 2 := by positivity
    have hpow0 : (0 : ℝ) ≤ ((Fintype.card Q : ℝ) / 2) ^ K.card := pow_nonneg hM0 _
    have hS0 : (0 : ℝ) ≤ ((mapsInto (insert a K) D).card : ℝ) := Nat.cast_nonneg _
    have hS0' : (0 : ℝ) ≤ ((mapsInto K D).card : ℝ) := Nat.cast_nonneg _
    calc ((mapsInto (insert a K) D).card : ℝ) * ((Fintype.card Q : ℝ) / 2) ^ (K.card + 1)
        = ((mapsInto (insert a K) D).card : ℝ) * ((Fintype.card Q : ℝ) / 2) *
            ((Fintype.card Q : ℝ) / 2) ^ K.card := by ring
      _ ≤ ((mapsInto (insert a K) D).card : ℝ) * ((Fintype.card Q : ℝ) - K.card) *
            ((Fintype.card Q : ℝ) / 2) ^ K.card :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhalf hS0) hpow0
      _ ≤ ((mapsInto K D).card : ℝ) * D.card * ((Fintype.card Q : ℝ) / 2) ^ K.card :=
          mul_le_mul_of_nonneg_right hstep hpow0
      _ ≤ ((mapsInto K D).card : ℝ) * d * ((Fintype.card Q : ℝ) / 2) ^ K.card :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hS0') hpow0
      _ = ((mapsInto K D).card : ℝ) * ((Fintype.card Q : ℝ) / 2) ^ K.card * d := by ring
      _ ≤ (Fintype.card (Q ≃ X) : ℝ) * d ^ K.card * d := mul_le_mul_of_nonneg_right ih' hd0
      _ = (Fintype.card (Q ≃ X) : ℝ) * d ^ (K.card + 1) := by ring

end Counting

variable {m k : ℕ}

lemma shift_left_injective (hk : 3 * k ≤ m) (a : Fin m → Bool) :
    Function.Injective (fun t : Fin k → Bool => shift t a) := by
  intro t t' h
  funext i
  have h1 : firstBits hk (shift t a) i = firstBits hk (shift t' a) i := by
    have h2 : shift t a = shift t' a := h
    rw [h2]
  rw [firstBits_shift, firstBits_shift] at h1
  revert h1
  cases firstBits hk a i <;> cases t i <;> cases t' i <;> simp

/-- **A regular base labelling exists.** If the numerical condition holds, some bijection maps
fewer than `T` points of every block into every neighbourhood `nbY H y`. -/
theorem exists_regular_labelling (hk : 3 * k ≤ m) (hkm : 2 * 2 ^ k ≤ 2 ^ m)
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (d : ℝ)
    (hdegY : ∀ y, ((nbY H y).card : ℝ) ≤ d) (T : ℕ)
    (hT : (2 : ℝ) ^ m * (2 : ℝ) ^ m * ((Nat.choose (2 ^ k) T : ℝ) * (2 * d / 2 ^ m) ^ T) < 1) :
    ∃ φ : (Fin m → Bool) → Fin (2 ^ m), Function.Injective φ ∧
      ∀ a y, (Finset.univ.filter (fun t : Fin k → Bool => φ (shift t a) ∈ nbY H y)).card < T := by
  have hcardQ : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
  have hcardt : Fintype.card (Fin k → Bool) = 2 ^ k := by simp
  have hQR : (Fintype.card (Fin m → Bool) : ℝ) = 2 ^ m := by simp
  have hd0 : 0 ≤ d := le_trans (Nat.cast_nonneg _) (hdegY ⟨0, by positivity⟩)
  -- the bijections form a non-empty finite type
  have hne : Nonempty ((Fin m → Bool) ≃ Fin (2 ^ m)) :=
    ⟨Fintype.equivOfCardEq (by rw [hcardQ, Fintype.card_fin])⟩
  have hN : (0 : ℝ) < Fintype.card ((Fin m → Bool) ≃ Fin (2 ^ m)) := by
    exact_mod_cast Fintype.card_pos
  -- the bad bijections for a point `a` and a vertex `y`
  obtain ⟨bad, hbad⟩ : ∃ bad : (Fin m → Bool) → Fin (2 ^ m) →
      Finset ((Fin m → Bool) ≃ Fin (2 ^ m)), ∀ a y e, e ∈ bad a y ↔
        T ≤ (Finset.univ.filter (fun t : Fin k → Bool => e (shift t a) ∈ nbY H y)).card :=
    ⟨fun a y => Finset.univ.filter (fun e =>
      T ≤ (Finset.univ.filter (fun t : Fin k → Bool => e (shift t a) ∈ nbY H y)).card),
      fun a y e => by simp⟩
  have hbadcard : ∀ a y, ((bad a y).card : ℝ) ≤
      Fintype.card ((Fin m → Bool) ≃ Fin (2 ^ m)) *
        ((Nat.choose (2 ^ k) T : ℝ) * (2 * d / 2 ^ m) ^ T) := by
    intro a y
    have hsub : bad a y ⊆ (Finset.powersetCard T (Finset.univ : Finset (Fin k → Bool))).biUnion
        (fun K => mapsInto (K.image (fun t => shift t a)) (nbY H y)) := by
      intro e he
      rw [hbad] at he
      obtain ⟨K, hK1, hK2⟩ := Finset.exists_subset_card_eq he
      rw [Finset.mem_biUnion]
      refine ⟨K, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hK2⟩, ?_⟩
      rw [mem_mapsInto]
      intro q hq
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
      exact (Finset.mem_filter.mp (hK1 ht)).2
    have hone : ∀ K ∈ Finset.powersetCard T (Finset.univ : Finset (Fin k → Bool)),
        ((mapsInto (K.image (fun t => shift t a)) (nbY H y)).card : ℝ) ≤
          Fintype.card ((Fin m → Bool) ≃ Fin (2 ^ m)) * (2 * d / 2 ^ m) ^ T := by
      intro K hK
      have hKcard : K.card = T := (Finset.mem_powersetCard.mp hK).2
      have himg : (K.image (fun t => shift t a)).card = T := by
        rw [Finset.card_image_of_injective _ (shift_left_injective hk a), hKcard]
      have hTle : T ≤ 2 ^ k := by
        rw [← hKcard, ← hcardt]
        exact Finset.card_le_univ K
      have h2T : 2 * (K.image (fun t => shift t a)).card ≤ Fintype.card (Fin m → Bool) := by
        rw [himg, hcardQ]
        omega
      have h := card_mapsInto_le (nbY H y) d (hdegY y) (K.image (fun t => shift t a)) h2T
      rw [himg, hQR] at h
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ m / 2) ^ T := by positivity
      have hrw : (2 * d / 2 ^ m) ^ T = d ^ T / ((2 : ℝ) ^ m / 2) ^ T := by
        rw [← div_pow]
        congr 1
        field_simp
      rw [hrw, ← mul_div_assoc, le_div_iff₀ hpos]
      exact h
    calc ((bad a y).card : ℝ)
        ≤ (((Finset.powersetCard T (Finset.univ : Finset (Fin k → Bool))).biUnion
            (fun K => mapsInto (K.image (fun t => shift t a)) (nbY H y))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ K ∈ Finset.powersetCard T (Finset.univ : Finset (Fin k → Bool)),
            ((mapsInto (K.image (fun t => shift t a)) (nbY H y)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _K ∈ Finset.powersetCard T (Finset.univ : Finset (Fin k → Bool)),
            (Fintype.card ((Fin m → Bool) ≃ Fin (2 ^ m)) : ℝ) * (2 * d / 2 ^ m) ^ T :=
          Finset.sum_le_sum hone
      _ = Fintype.card ((Fin m → Bool) ≃ Fin (2 ^ m)) *
            ((Nat.choose (2 ^ k) T : ℝ) * (2 * d / 2 ^ m) ^ T) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, hcardt, nsmul_eq_mul]
          ring
  -- some bijection is not bad
  have hex : ∃ e : (Fin m → Bool) ≃ Fin (2 ^ m), ∀ a y, e ∉ bad a y := by
    by_contra hcon
    have hall : ∀ e : (Fin m → Bool) ≃ Fin (2 ^ m), ∃ a y, e ∈ bad a y := by
      intro e
      by_contra he
      exact hcon ⟨e, fun a y hmem => he ⟨a, y, hmem⟩⟩
    have hcover : (Finset.univ : Finset ((Fin m → Bool) ≃ Fin (2 ^ m))) ⊆
        (Finset.univ : Finset ((Fin m → Bool) × Fin (2 ^ m))).biUnion
          (fun p => bad p.1 p.2) := by
      intro e _
      obtain ⟨a, y, hmem⟩ := hall e
      exact Finset.mem_biUnion.mpr ⟨(a, y), Finset.mem_univ _, hmem⟩
    have h1 : (Fintype.card ((Fin m → Bool) ≃ Fin (2 ^ m)) : ℝ) ≤
        ∑ p : (Fin m → Bool) × Fin (2 ^ m), ((bad p.1 p.2).card : ℝ) := by
      have h2 := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      rw [Finset.card_univ] at h2
      exact_mod_cast h2
    have h3 : ∑ p : (Fin m → Bool) × Fin (2 ^ m), ((bad p.1 p.2).card : ℝ) ≤
        (2 : ℝ) ^ m * (2 : ℝ) ^ m * (Fintype.card ((Fin m → Bool) ≃ Fin (2 ^ m)) *
          ((Nat.choose (2 ^ k) T : ℝ) * (2 * d / 2 ^ m) ^ T)) := by
      calc ∑ p : (Fin m → Bool) × Fin (2 ^ m), ((bad p.1 p.2).card : ℝ)
          ≤ ∑ _p : (Fin m → Bool) × Fin (2 ^ m),
              (Fintype.card ((Fin m → Bool) ≃ Fin (2 ^ m)) : ℝ) *
                ((Nat.choose (2 ^ k) T : ℝ) * (2 * d / 2 ^ m) ^ T) :=
            Finset.sum_le_sum (fun p _ => hbadcard p.1 p.2)
        _ = (2 : ℝ) ^ m * (2 : ℝ) ^ m * (Fintype.card ((Fin m → Bool) ≃ Fin (2 ^ m)) *
              ((Nat.choose (2 ^ k) T : ℝ) * (2 * d / 2 ^ m) ^ T)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, hcardQ, Fintype.card_fin,
              nsmul_eq_mul]
            push_cast
            ring
    have h4 : (2 : ℝ) ^ m * (2 : ℝ) ^ m * (Fintype.card ((Fin m → Bool) ≃ Fin (2 ^ m)) *
        ((Nat.choose (2 ^ k) T : ℝ) * (2 * d / 2 ^ m) ^ T)) <
        Fintype.card ((Fin m → Bool) ≃ Fin (2 ^ m)) := by
      have := mul_lt_mul_of_pos_left hT hN
      linarith
    linarith
  obtain ⟨e, he⟩ := hex
  refine ⟨e, e.injective, fun a y => ?_⟩
  have := he a y
  rw [hbad, not_le] at this
  exact this

end Regular

/- ### Assembly -/

section Assembly

/-- **Hall's condition from second moments** (Step 6 of `LOG_IMPROVEMENT.md`). The sets `C w`
are the candidates of the places `w : R`. The numbers `π w y` play the role of the probabilities
`P(y ∈ C w)`; only `p₀ ≤ π w y ≤ 1` is used. Suppose that every place has at least `κ·M`
candidates, that every vertex is a candidate of at least `κ·M` places (`M` is the number of
places), and that the centred indicators `ξ w y = 1[y ∈ C w] − π w y` satisfy
`∑_{y ≠ y'} |∑_w ξ w y · ξ w y'| ≤ ε·M³`. If `κ + ε·M < κ³·M·p₀²`, there is an injection that
maps every place to one of its candidates. -/
theorem exists_matching_of_second_moment {R T : Type*} [Fintype R] [Fintype T]
    [DecidableEq R] [DecidableEq T] (C : R → Finset T) (π : R → T → ℝ)
    (κ ε p₀ : ℝ) (hcard : Fintype.card R = Fintype.card T)
    (hκ : 0 < κ) (hε : 0 ≤ ε) (hp₀ : 0 < p₀)
    (hπ : ∀ w y, p₀ ≤ π w y ∧ π w y ≤ 1)
    (ha : ∀ w, κ * Fintype.card R ≤ (C w).card)
    (hb : ∀ y, κ * Fintype.card R ≤ ((univ : Finset R).filter (fun w => y ∈ C w)).card)
    (hc : ∑ y, ∑ y' ∈ (univ : Finset T).erase y,
        |∑ w, ((if y ∈ C w then (1 : ℝ) else 0) - π w y) *
          ((if y' ∈ C w then (1 : ℝ) else 0) - π w y')| ≤ ε * (Fintype.card R : ℝ) ^ 3)
    (hnum : κ + ε * Fintype.card R < κ ^ 3 * Fintype.card R * p₀ ^ 2) :
    ∃ g : R → T, Function.Injective g ∧ ∀ w, g w ∈ C w := by
  rw [← Finset.all_card_le_biUnion_card_iff_exists_injective]
  intro S
  by_contra hlt
  rw [not_le] at hlt
  -- notation
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (Fintype.card R : ℝ) := ⟨_, rfl⟩
  rw [← hM] at ha hb hc hnum
  obtain ⟨ξ, hξ⟩ : ∃ ξ : R → T → ℝ,
      ∀ w y, ξ w y = (if y ∈ C w then (1 : ℝ) else 0) - π w y := ⟨_, fun _ _ => rfl⟩
  have hc' : ∑ y, ∑ y' ∈ (univ : Finset T).erase y, |∑ w, ξ w y * ξ w y'| ≤ ε * M ^ 3 := by
    simpa only [hξ] using hc
  have hSpos : 0 < S.card := lt_of_le_of_lt (Nat.zero_le _) hlt
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hSpos
  have hMpos : 0 < M := by
    have : 0 < Fintype.card R := Fintype.card_pos_iff.mpr ⟨w₀⟩
    rw [hM]
    exact_mod_cast this
  have hlt' : ((S.biUnion C).card : ℝ) < (S.card : ℝ) := by exact_mod_cast hlt
  -- every place has many candidates, so `S` is large
  have hS1 : κ * M < S.card := by
    have h1 : (C w₀).card ≤ (S.biUnion C).card :=
      Finset.card_le_card (Finset.subset_biUnion_of_mem C hw₀)
    have h2 : ((C w₀).card : ℝ) ≤ ((S.biUnion C).card : ℝ) := by exact_mod_cast h1
    linarith [ha w₀]
  -- the vertices that are candidates of no place of `S`
  obtain ⟨U, hU⟩ : ∃ U : Finset T, U = (S.biUnion C)ᶜ := ⟨_, rfl⟩
  have hUcard : (U.card : ℝ) = M - (S.biUnion C).card := by
    rw [hU, Finset.card_compl]
    have hle : (S.biUnion C).card ≤ Fintype.card T := Finset.card_le_univ _
    rw [Nat.cast_sub hle, ← hcard, hM]
  have hUgt : M - S.card < U.card := by
    rw [hUcard]
    linarith
  have hUmem : ∀ y ∈ U, ∀ w ∈ S, y ∉ C w := by
    intro y hy w hw hyw
    rw [hU, Finset.mem_compl] at hy
    exact hy (Finset.mem_biUnion.mpr ⟨w, hw, hyw⟩)
  have hSM : (S.card : ℝ) ≤ M := by
    have := Finset.card_le_univ S
    rw [hM]
    exact_mod_cast this
  have hUne : U.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < U.card := by linarith
    exact_mod_cast this
  -- every vertex is a candidate of many places, so `S` is not too large
  have hS2 : (S.card : ℝ) ≤ M - κ * M := by
    obtain ⟨y, hy⟩ := hUne
    have hsub : (univ : Finset R).filter (fun w => y ∈ C w) ⊆ Sᶜ := by
      intro w hw
      rw [Finset.mem_compl]
      intro hwS
      exact hUmem y hy w hwS (Finset.mem_filter.mp hw).2
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_compl] at h1
    have hle : S.card ≤ Fintype.card R := Finset.card_le_univ _
    have h2 : (((univ : Finset R).filter (fun w => y ∈ C w)).card : ℝ) ≤
        ((Fintype.card R - S.card : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_sub hle, ← hM] at h2
    linarith [hb y]
  -- a test set of size `⌈κ M⌉` inside `U`
  have hτle : ⌈κ * M⌉₊ ≤ U.card := by
    rw [Nat.ceil_le]
    linarith
  obtain ⟨T₀, hT₀U, hT₀card⟩ := Finset.exists_subset_card_eq hτle
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = (T₀.card : ℝ) := ⟨_, rfl⟩
  have hτge : κ * M ≤ τ := by
    rw [hτ, hT₀card]
    exact Nat.le_ceil _
  have hτ0 : 0 < τ := lt_of_lt_of_le (mul_pos hκ hMpos) hτge
  have hξ1 : ∀ w y, ξ w y * ξ w y ≤ 1 := by
    intro w y
    obtain ⟨h1, h2⟩ := hπ w y
    rw [hξ]
    split_ifs
    · have h3 : 0 ≤ 1 - π w y := by linarith
      have h4 : 1 - π w y ≤ 1 := by linarith
      nlinarith
    · nlinarith
  -- upper bound for the second moment
  have hupper : ∑ w, (∑ y ∈ T₀, ξ w y) ^ 2 ≤ τ * M + ε * M ^ 3 := by
    have hexp : ∑ w, (∑ y ∈ T₀, ξ w y) ^ 2 =
        ∑ y ∈ T₀, ∑ y' ∈ T₀, ∑ w, ξ w y * ξ w y' := by
      have hsq : ∀ w, (∑ y ∈ T₀, ξ w y) ^ 2 = ∑ y ∈ T₀, ∑ y' ∈ T₀, ξ w y * ξ w y' := by
        intro w
        rw [sq, Finset.sum_mul_sum]
      rw [Finset.sum_congr rfl (fun w _ => hsq w), Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Finset.sum_comm]
    rw [hexp]
    have hsplit : ∀ y ∈ T₀, ∑ y' ∈ T₀, ∑ w, ξ w y * ξ w y' =
        (∑ w, ξ w y * ξ w y) + ∑ y' ∈ T₀.erase y, ∑ w, ξ w y * ξ w y' := by
      intro y hy
      rw [← Finset.add_sum_erase T₀ _ hy]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hdiag : ∑ y ∈ T₀, ∑ w, ξ w y * ξ w y ≤ τ * M := by
      calc ∑ y ∈ T₀, ∑ w, ξ w y * ξ w y ≤ ∑ y ∈ T₀, M := by
            refine Finset.sum_le_sum (fun y _ => ?_)
            calc ∑ w, ξ w y * ξ w y ≤ ∑ _w : R, (1 : ℝ) :=
                  Finset.sum_le_sum (fun w _ => hξ1 w y)
              _ = M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hM]
        _ = τ * M := by rw [Finset.sum_const, nsmul_eq_mul, hτ]
    have hoff : ∑ y ∈ T₀, ∑ y' ∈ T₀.erase y, ∑ w, ξ w y * ξ w y' ≤ ε * M ^ 3 := by
      calc ∑ y ∈ T₀, ∑ y' ∈ T₀.erase y, ∑ w, ξ w y * ξ w y'
          ≤ ∑ y ∈ T₀, ∑ y' ∈ T₀.erase y, |∑ w, ξ w y * ξ w y'| :=
            Finset.sum_le_sum (fun y _ => Finset.sum_le_sum (fun y' _ => le_abs_self _))
        _ ≤ ∑ y ∈ T₀, ∑ y' ∈ (univ : Finset T).erase y, |∑ w, ξ w y * ξ w y'| := by
            refine Finset.sum_le_sum (fun y _ => ?_)
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
            exact Finset.erase_subset_erase y (Finset.subset_univ T₀)
        _ ≤ ∑ y, ∑ y' ∈ (univ : Finset T).erase y, |∑ w, ξ w y * ξ w y'| := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T₀) ?_
            intro y _ _
            exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        _ ≤ ε * M ^ 3 := hc'
    linarith
  -- lower bound: every place of `S` contributes at least `(p₀ τ)²`
  have hlower : (S.card : ℝ) * (p₀ * τ) ^ 2 ≤ ∑ w, (∑ y ∈ T₀, ξ w y) ^ 2 := by
    calc (S.card : ℝ) * (p₀ * τ) ^ 2 = ∑ _w ∈ S, (p₀ * τ) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ S, (∑ y ∈ T₀, ξ w y) ^ 2 := by
          refine Finset.sum_le_sum (fun w hw => ?_)
          have hval : ∑ y ∈ T₀, ξ w y = -∑ y ∈ T₀, π w y := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl (fun y hy => ?_)
            have hy' : y ∉ C w := hUmem y (hT₀U hy) w hw
            rw [hξ, if_neg hy', zero_sub]
          rw [hval, neg_sq]
          have hsum : p₀ * τ ≤ ∑ y ∈ T₀, π w y := by
            calc p₀ * τ = ∑ _y ∈ T₀, p₀ := by
                  rw [Finset.sum_const, nsmul_eq_mul, hτ]; ring
              _ ≤ ∑ y ∈ T₀, π w y := Finset.sum_le_sum (fun y _ => (hπ w y).1)
          exact pow_le_pow_left₀ (mul_nonneg hp₀.le hτ0.le) hsum 2
      _ ≤ ∑ w, (∑ y ∈ T₀, ξ w y) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            (fun _ _ _ => sq_nonneg _)
  -- the two bounds contradict the numerical hypothesis
  have hmain : (S.card : ℝ) * (p₀ * τ) ^ 2 ≤ τ * M + ε * M ^ 3 := le_trans hlower hupper
  have h1 : 1 < κ ^ 2 * p₀ ^ 2 * M := by
    have h0 : κ < κ ^ 3 * M * p₀ ^ 2 := by nlinarith [mul_nonneg hε hMpos.le]
    have h' : κ * 1 < κ * (κ ^ 2 * p₀ ^ 2 * M) := by nlinarith
    exact lt_of_mul_lt_mul_left h' hκ.le
  have h2 : 0 ≤ (τ - κ * M) * (κ * p₀ ^ 2 * (τ + κ * M) - 1) := by
    apply mul_nonneg (by linarith)
    have h20 : κ * p₀ ^ 2 * (2 * (κ * M)) ≤ κ * p₀ ^ 2 * (τ + κ * M) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have h3 : 0 < κ * p₀ ^ 2 * τ ^ 2 - τ - ε * M ^ 2 := by
    have h4 : 0 < M * (κ ^ 3 * M * p₀ ^ 2 - κ - ε * M) := mul_pos hMpos (by linarith)
    nlinarith [h2, h4]
  have h5 : κ * M * (p₀ * τ) ^ 2 < (S.card : ℝ) * (p₀ * τ) ^ 2 :=
    mul_lt_mul_of_pos_right hS1 (by positivity)
  have h6 : κ * M * (p₀ * τ) ^ 2 < τ * M + ε * M ^ 3 := lt_of_lt_of_le h5 hmain
  nlinarith [mul_pos hMpos h3, h6]

variable {m k : ℕ}

/-- **Assembly.** Given a regular base labelling and numbers `x`, `b`, `t` that satisfy the
numerical conditions, some placement by block translations admits a labelling of the cube that
avoids `H`: the three good events (all places have many candidates, all vertices have many
places, the second moment is small) hold at the same time, and the second-moment form of
Hall's condition gives the second labelling. -/
theorem exists_labelling_of_numeric (hk : 3 * k ≤ m) (H : Finset (Fin (2 ^ m) × Fin (2 ^ m)))
    (φ : (Fin m → Bool) → Fin (2 ^ m)) (hφ : Function.Injective φ)
    (θ Δ x b t : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hΔ : 0 < Δ)
    (hreg : ∀ a y, rho k φ a (nbY H y) ≤ θ)
    (hdegX : ∀ x', ((Finset.univ.filter (fun y => (x', y) ∈ H)).card : ℝ) ≤ Δ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hx : Real.exp (-((1 - θ) ^ (m + 1) * 2 ^ m) ^ 2 / (2 * (m + 1) * Δ ^ 2)) ≤
      x * (1 - x) ^ ((m + 1) * (2 ^ k * (m + 1))))
    (hb : 0 < b)
    (hb2 : (2 : ℝ) ^ m * (((m : ℝ) + 1) * ((2 : ℝ) ^ k * ((m : ℝ) + 1)) + 1) ≤ b ^ 2)
    (ht : 0 ≤ t)
    (hprob : (2 : ℝ) ^ m *
        Real.exp (-((1 - θ) ^ (m + 1) * 2 ^ m) ^ 2 / (2 * (2 ^ m * (2 ^ k * (m + 1)) ^ 2))) +
        Real.exp (-2 * t ^ 2 / ((2 : ℝ) ^ m *
          ((2 : ℝ) ^ m * (2 : ℝ) ^ m * (2 * ((2 : ℝ) ^ k * ((m : ℝ) + 1)))) ^ 2)) <
        (1 - x) ^ (2 ^ m))
    (hnum : (1 - θ) ^ (m + 1) / 2 +
        (((2 : ℝ) ^ m * (((m : ℝ) + 1) * (Δ ^ 2 + (2 : ℝ) ^ m * (2 : ℝ) ^ m * θ ^ 2)) +
          (2 : ℝ) ^ m * (2 : ℝ) ^ m * b) + t) / ((2 : ℝ) ^ m) ^ 3 * (2 : ℝ) ^ m <
        ((1 - θ) ^ (m + 1) / 2) ^ 3 * (2 : ℝ) ^ m * ((1 - θ) ^ (m + 1)) ^ 2) :
    ∃ f g : (Fin m → Bool) → Fin (2 ^ m), Function.Injective f ∧ Function.Injective g ∧
      ∀ a a', (Finset.univ.filter (fun i => a i ≠ a' i)).card ≤ 1 → (f a, g a') ∉ H := by
  have hN : (0 : ℝ) < Fintype.card ((Fin m → Bool) → (Fin k → Bool)) := by
    exact_mod_cast Fintype.card_pos
  have hp0 : (0 : ℝ) < (1 - θ) ^ (m + 1) := pow_pos (by linarith) _
  have hM : (Fintype.card (Fin m → Bool) : ℝ) = 2 ^ m := by simp
  have hE₀0 : (0 : ℝ) ≤ ((2 : ℝ) ^ m * (((m : ℝ) + 1) * (Δ ^ 2 + (2 : ℝ) ^ m * (2 : ℝ) ^ m * θ ^ 2)) +
          (2 : ℝ) ^ m * (2 : ℝ) ^ m * b) := by
    have := hb.le
    positivity
  -- the three sets of translation patterns
  obtain ⟨A₁, hA₁mem, hA₁card⟩ : ∃ A₁ : Finset ((Fin m → Bool) → (Fin k → Bool)),
      (∀ τ, τ ∈ A₁ ↔ ∀ w, (1 - θ) ^ (m + 1) * 2 ^ m / 2 ≤ ((cand hk φ H τ w).card : ℝ)) ∧
      (1 - x) ^ (2 ^ m) * Fintype.card ((Fin m → Bool) → (Fin k → Bool)) ≤ (A₁.card : ℝ) :=
    ⟨_, fun τ => by simp,
      card_all_many_cand_ge hk φ H θ Δ hθ0 hθ1.le hΔ hreg hdegX x hx0 hx1 hx⟩
  have hall : ∀ y : Fin (2 ^ m), ∃ S : Finset ((Fin m → Bool) → (Fin k → Bool)),
      (∀ τ, τ ∈ S ↔ (((Finset.univ : Finset (Fin m → Bool)).filter
        (fun w => y ∈ cand hk φ H τ w)).card : ℝ) < (1 - θ) ^ (m + 1) * 2 ^ m / 2) ∧
      (S.card : ℝ) ≤ Fintype.card ((Fin m → Bool) → (Fin k → Bool)) *
        Real.exp (-((1 - θ) ^ (m + 1) * 2 ^ m) ^ 2 / (2 * (2 ^ m * (2 ^ k * (m + 1)) ^ 2))) :=
    fun y => ⟨_, fun τ => by simp, card_few_places_le hk φ H θ hθ0 hθ1.le hreg y⟩
  choose S hSmem hScard using hall
  obtain ⟨B₃, hB₃mem, hB₃card⟩ : ∃ B₃ : Finset ((Fin m → Bool) → (Fin k → Bool)),
      (∀ τ, τ ∈ B₃ ↔ ((2 : ℝ) ^ m * (((m : ℝ) + 1) * (Δ ^ 2 + (2 : ℝ) ^ m * (2 : ℝ) ^ m * θ ^ 2)) +
          (2 : ℝ) ^ m * (2 : ℝ) ^ m * b) + t ≤ secondMoment hk φ H τ) ∧
      (B₃.card : ℝ) ≤ Fintype.card ((Fin m → Bool) → (Fin k → Bool)) *
        Real.exp (-2 * t ^ 2 / ((2 : ℝ) ^ m *
          ((2 : ℝ) ^ m * (2 : ℝ) ^ m * (2 * ((2 : ℝ) ^ k * ((m : ℝ) + 1)))) ^ 2)) :=
    ⟨_, fun τ => by simp, card_large_secondMoment_le hk φ H _ t
      (avg_secondMoment_le hk φ H θ Δ b hθ0 hreg hdegX hb hb2) ht⟩
  -- a good translation pattern
  have hex : ∃ τ, τ ∈ A₁ ∧ (∀ y, τ ∉ S y) ∧ τ ∉ B₃ := by
    by_contra hcon
    have hsub : A₁ ⊆ (Finset.univ.biUnion S) ∪ B₃ := by
      intro τ hτ
      by_contra hnot
      rw [Finset.mem_union, not_or, Finset.mem_biUnion] at hnot
      exact hcon ⟨τ, hτ, fun y hy => hnot.1 ⟨y, Finset.mem_univ _, hy⟩, hnot.2⟩
    have h1 : (A₁.card : ℝ) ≤ ((Finset.univ.biUnion S).card : ℝ) + B₃.card := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : ((Finset.univ.biUnion S).card : ℝ) ≤ (2 : ℝ) ^ m *
        (Fintype.card ((Fin m → Bool) → (Fin k → Bool)) *
          Real.exp (-((1 - θ) ^ (m + 1) * 2 ^ m) ^ 2 / (2 * (2 ^ m * (2 ^ k * (m + 1)) ^ 2)))) := by
      calc ((Finset.univ.biUnion S).card : ℝ) ≤ ∑ y : Fin (2 ^ m), ((S y).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _y : Fin (2 ^ m), (Fintype.card ((Fin m → Bool) → (Fin k → Bool)) : ℝ) *
              Real.exp (-((1 - θ) ^ (m + 1) * 2 ^ m) ^ 2 / (2 * (2 ^ m * (2 ^ k * (m + 1)) ^ 2))) :=
            Finset.sum_le_sum (fun y _ => hScard y)
        _ = (2 : ℝ) ^ m * (Fintype.card ((Fin m → Bool) → (Fin k → Bool)) *
              Real.exp (-((1 - θ) ^ (m + 1) * 2 ^ m) ^ 2 / (2 * (2 ^ m * (2 ^ k * (m + 1)) ^ 2)))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            rfl
    have h3 : (2 : ℝ) ^ m * (Fintype.card ((Fin m → Bool) → (Fin k → Bool)) *
          Real.exp (-((1 - θ) ^ (m + 1) * 2 ^ m) ^ 2 / (2 * (2 ^ m * (2 ^ k * (m + 1)) ^ 2)))) +
        Fintype.card ((Fin m → Bool) → (Fin k → Bool)) *
          Real.exp (-2 * t ^ 2 / ((2 : ℝ) ^ m *
          ((2 : ℝ) ^ m * (2 : ℝ) ^ m * (2 * ((2 : ℝ) ^ k * ((m : ℝ) + 1)))) ^ 2)) <
        (1 - x) ^ (2 ^ m) * Fintype.card ((Fin m → Bool) → (Fin k → Bool)) := by
      have h := mul_lt_mul_of_pos_right hprob hN
      calc (2 : ℝ) ^ m * (Fintype.card ((Fin m → Bool) → (Fin k → Bool)) *
              Real.exp (-((1 - θ) ^ (m + 1) * 2 ^ m) ^ 2 / (2 * (2 ^ m * (2 ^ k * (m + 1)) ^ 2)))) +
            Fintype.card ((Fin m → Bool) → (Fin k → Bool)) *
              Real.exp (-2 * t ^ 2 / ((2 : ℝ) ^ m *
          ((2 : ℝ) ^ m * (2 : ℝ) ^ m * (2 * ((2 : ℝ) ^ k * ((m : ℝ) + 1)))) ^ 2))
          = ((2 : ℝ) ^ m * Real.exp (-((1 - θ) ^ (m + 1) * 2 ^ m) ^ 2 / (2 * (2 ^ m * (2 ^ k * (m + 1)) ^ 2))) +
              Real.exp (-2 * t ^ 2 / ((2 : ℝ) ^ m *
          ((2 : ℝ) ^ m * (2 : ℝ) ^ m * (2 * ((2 : ℝ) ^ k * ((m : ℝ) + 1)))) ^ 2))) *
              Fintype.card ((Fin m → Bool) → (Fin k → Bool)) := by ring
        _ < (1 - x) ^ (2 ^ m) * Fintype.card ((Fin m → Bool) → (Fin k → Bool)) := h
    linarith
  obtain ⟨τ, hτ1, hτ2, hτ3⟩ := hex
  rw [hA₁mem] at hτ1
  rw [hB₃mem, not_le] at hτ3
  -- the hypotheses of the second-moment form of Hall's condition
  have hπ : ∀ (w : Fin m → Bool) (y : Fin (2 ^ m)),
      (1 - θ) ^ (m + 1) ≤ candProb k φ H w y ∧ candProb k φ H w y ≤ 1 :=
    fun w y => ⟨candProb_ge φ H θ hθ0 hθ1.le hreg w y, candProb_le_one k φ H w y⟩
  have hrw : (1 - θ) ^ (m + 1) / 2 * (2 : ℝ) ^ m = (1 - θ) ^ (m + 1) * 2 ^ m / 2 := by ring
  have ha' : ∀ w : Fin m → Bool, (1 - θ) ^ (m + 1) / 2 * (Fintype.card (Fin m → Bool) : ℝ) ≤
      ((cand hk φ H τ w).card : ℝ) := by
    intro w
    rw [hM, hrw]
    exact hτ1 w
  have hb' : ∀ y : Fin (2 ^ m), (1 - θ) ^ (m + 1) / 2 * (Fintype.card (Fin m → Bool) : ℝ) ≤
      (((Finset.univ : Finset (Fin m → Bool)).filter
        (fun w => y ∈ cand hk φ H τ w)).card : ℝ) := by
    intro y
    have h := hτ2 y
    rw [hSmem, not_lt] at h
    rw [hM, hrw]
    exact h
  have hc' : secondMoment hk φ H τ ≤
      (((2 : ℝ) ^ m * (((m : ℝ) + 1) * (Δ ^ 2 + (2 : ℝ) ^ m * (2 : ℝ) ^ m * θ ^ 2)) +
          (2 : ℝ) ^ m * (2 : ℝ) ^ m * b) + t) / ((2 : ℝ) ^ m) ^ 3 *
        (Fintype.card (Fin m → Bool) : ℝ) ^ 3 := by
    rw [hM, div_mul_cancel₀ _ (by positivity)]
    exact hτ3.le
  have hnum' : (1 - θ) ^ (m + 1) / 2 +
      (((2 : ℝ) ^ m * (((m : ℝ) + 1) * (Δ ^ 2 + (2 : ℝ) ^ m * (2 : ℝ) ^ m * θ ^ 2)) +
          (2 : ℝ) ^ m * (2 : ℝ) ^ m * b) + t) / ((2 : ℝ) ^ m) ^ 3 *
        (Fintype.card (Fin m → Bool) : ℝ) <
      ((1 - θ) ^ (m + 1) / 2) ^ 3 * (Fintype.card (Fin m → Bool) : ℝ) *
        ((1 - θ) ^ (m + 1)) ^ 2 := by
    rw [hM]
    exact hnum
  have hε : (0 : ℝ) ≤ (((2 : ℝ) ^ m * (((m : ℝ) + 1) * (Δ ^ 2 + (2 : ℝ) ^ m * (2 : ℝ) ^ m * θ ^ 2)) +
          (2 : ℝ) ^ m * (2 : ℝ) ^ m * b) + t) / ((2 : ℝ) ^ m) ^ 3 :=
    div_nonneg (by linarith) (by positivity)
  obtain ⟨g, hginj, hg⟩ := exists_matching_of_second_moment (cand hk φ H τ) (candProb k φ H)
    ((1 - θ) ^ (m + 1) / 2)
    ((((2 : ℝ) ^ m * (((m : ℝ) + 1) * (Δ ^ 2 + (2 : ℝ) ^ m * (2 : ℝ) ^ m * θ ^ 2)) +
          (2 : ℝ) ^ m * (2 : ℝ) ^ m * b) + t) / ((2 : ℝ) ^ m) ^ 3)
    ((1 - θ) ^ (m + 1)) (by simp) (half_pos hp0) hε hp0 hπ ha' hb' hc' hnum'
  refine ⟨place hk φ τ, g, place_injective hk hφ τ, hginj, fun a a' haa' => ?_⟩
  have hmem := hg a'
  rw [mem_cand] at hmem
  exact hmem a (mem_nbhd.mpr haa')

end Assembly

/- ### Numerical lemmas -/

section Numerics

/-- A polynomial times a decaying exponential is small: an explicit threshold. -/
lemma mul_pow_mul_exp_neg_le_one (K c : ℝ) (hK : 0 ≤ K) (hc : 0 < c) (A m : ℕ) (hm1 : 1 ≤ m)
    (hm : K * (A + 1).factorial / c ^ (A + 1) ≤ m) :
    K * (m : ℝ) ^ A * Real.exp (-(c * m)) ≤ 1 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hy : 0 < c * m := mul_pos hc hm0
  have hfac : (0 : ℝ) < (A + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hpow : 0 < (c * m) ^ (A + 1) := pow_pos hy _
  have h1 := Real.pow_div_factorial_le_exp (c * m) hy.le (A + 1)
  rw [div_le_iff₀ hfac] at h1
  have h4 : K * (A + 1).factorial ≤ c ^ (A + 1) * m := by
    rw [div_le_iff₀ (pow_pos hc _)] at hm
    linarith
  have hexp : Real.exp (-(c * m)) * Real.exp (c * m) = 1 := by
    rw [← Real.exp_add]
    simp
  have hE0 : 0 ≤ Real.exp (-(c * m)) := (Real.exp_pos _).le
  have hmA : (0 : ℝ) ≤ (m : ℝ) ^ A := pow_nonneg hm0.le _
  have key : K * (m : ℝ) ^ A * Real.exp (-(c * m)) * (c * m) ^ (A + 1) ≤
      1 * (c * m) ^ (A + 1) := by
    calc K * (m : ℝ) ^ A * Real.exp (-(c * m)) * (c * m) ^ (A + 1)
        ≤ K * (m : ℝ) ^ A * Real.exp (-(c * m)) *
            (Real.exp (c * m) * (A + 1).factorial) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg hK hmA) hE0)
      _ = K * (A + 1).factorial * (m : ℝ) ^ A *
            (Real.exp (-(c * m)) * Real.exp (c * m)) := by ring
      _ = K * (A + 1).factorial * (m : ℝ) ^ A := by rw [hexp, mul_one]
      _ ≤ c ^ (A + 1) * m * (m : ℝ) ^ A := mul_le_mul_of_nonneg_right h4 hmA
      _ = 1 * (c * m) ^ (A + 1) := by ring
  exact le_of_mul_le_mul_right key hpow

/-- `exp (-2u) ≤ 1 - u` for `0 ≤ u ≤ 1/2`. -/
lemma exp_neg_two_mul_le (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    Real.exp (-(2 * u)) ≤ 1 - u := by
  have h1 := Real.add_one_le_exp (2 * u)
  have hexp : Real.exp (-(2 * u)) * Real.exp (2 * u) = 1 := by
    rw [← Real.exp_add]
    simp
  have hE0 : 0 < Real.exp (-(2 * u)) := Real.exp_pos _
  have hpos : (0 : ℝ) < 1 + 2 * u := by linarith
  have h2 : Real.exp (-(2 * u)) * (1 + 2 * u) ≤ (1 - u) * (1 + 2 * u) := by
    have h3 : Real.exp (-(2 * u)) * (1 + 2 * u) ≤ Real.exp (-(2 * u)) * Real.exp (2 * u) :=
      mul_le_mul_of_nonneg_left (by linarith) hE0.le
    nlinarith [mul_nonneg hu0 (by linarith : (0 : ℝ) ≤ 1 - 2 * u)]
  exact le_of_mul_le_mul_right h2 hpos

/-- A bound for a binomial coefficient times a small power. -/
lemma choose_mul_pow_le (s T : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (hT : 11 * δ * s ≤ T) :
    (Nat.choose s T : ℝ) * (2 * δ) ^ T ≤ (1 / 2) ^ T := by
  have hfac : (0 : ℝ) < T.factorial := by exact_mod_cast Nat.factorial_pos T
  have h1 : (Nat.choose s T : ℝ) ≤ (s : ℝ) ^ T / T.factorial := Nat.choose_le_pow_div T s
  have h2 : (T : ℝ) ^ T / T.factorial ≤ Real.exp T :=
    Real.pow_div_factorial_le_exp T (Nat.cast_nonneg T) T
  have h3 : Real.exp (T : ℝ) = Real.exp 1 ^ T := by
    rw [← Real.exp_nat_mul, mul_one]
  have he : Real.exp 1 ≤ 11 / 4 := by
    have := Real.exp_one_lt_d9
    linarith
  have he0 : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h4 : 2 * δ * s ≤ 2 / 11 * T := by linarith
  have h4' : (0 : ℝ) ≤ 2 * δ * s := by positivity
  have hpow0 : (0 : ℝ) ≤ (2 * δ) ^ T := by positivity
  calc (Nat.choose s T : ℝ) * (2 * δ) ^ T
      ≤ (s : ℝ) ^ T / T.factorial * (2 * δ) ^ T := mul_le_mul_of_nonneg_right h1 hpow0
    _ = (2 * δ * s) ^ T / T.factorial := by
        rw [mul_pow (2 * δ) (s : ℝ)]
        ring
    _ ≤ (2 / 11 * T) ^ T / T.factorial :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ h4' h4 T) hfac.le
    _ = (2 / 11) ^ T * ((T : ℝ) ^ T / T.factorial) := by
        rw [mul_pow]
        ring
    _ ≤ (2 / 11) ^ T * Real.exp T := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (2 / 11 * Real.exp 1) ^ T := by rw [h3, mul_pow]
    _ ≤ (1 / 2) ^ T := pow_le_pow_left₀ (by positivity) (by linarith) T

variable {m : ℕ}

lemma card_filter_fst_eq (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (x : Fin (2 ^ m)) :
    (Finset.univ.filter (fun y => (x, y) ∈ H)).card = (H.filter (fun p => p.1 = x)).card := by
  refine Finset.card_bij (fun y _ => (x, y)) ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨hy.2, rfl⟩
  · intro y _ y' _ h
    exact (Prod.mk.inj h).2
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨p1, p2⟩ := p
    obtain ⟨hpH, hp1⟩ := hp
    simp only at hp1
    subst hp1
    exact ⟨p2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpH⟩, rfl⟩

lemma card_nbY_eq (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (y : Fin (2 ^ m)) :
    (nbY H y).card = (H.filter (fun p => p.2 = y)).card := by
  unfold nbY
  refine Finset.card_bij (fun x _ => (x, y)) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.2, rfl⟩
  · intro x _ x' _ h
    exact (Prod.mk.inj h).1
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨p1, p2⟩ := p
    obtain ⟨hpH, hp2⟩ := hp
    simp only at hp2
    subst hp2
    exact ⟨p1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpH⟩, rfl⟩

/-- A lower bound for the probability that a vertex is a candidate of a place, when the
degrees are at most `(L / m) * 2 ^ m`. -/
noncomputable def pMin (L : ℝ) : ℝ := Real.exp (-(48 * L))

/-- The rate of the exponential bound for one place. -/
noncomputable def cOne (L : ℝ) : ℝ := pMin L ^ 2 / (4 * L ^ 2)

/-- The constant of the second-moment threshold. -/
noncomputable def cT (L : ℝ) : ℝ := pMin L ^ 5 / 16

lemma pMin_pos (L : ℝ) : 0 < pMin L := Real.exp_pos _

lemma pMin_le_one (L : ℝ) (hL : 0 ≤ L) : pMin L ≤ 1 := by
  unfold pMin
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr (by linarith)

end Numerics

/- ### The labelling under explicit conditions on the dimension -/

section Conditions

lemma pMin_le_pow (L θ : ℝ) (m : ℕ) (hm : 1 ≤ m) (hθ0 : 0 ≤ θ) (hθhalf : θ ≤ 1 / 2)
    (hθm : θ * m = 12 * L) : pMin L ≤ (1 - θ) ^ (m + 1) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1' := exp_neg_two_mul_le θ hθ0 hθhalf
  have h2' : Real.exp (-(2 * θ)) ^ (m + 1) ≤ (1 - θ) ^ (m + 1) :=
    pow_le_pow_left₀ (Real.exp_pos _).le h1' _
  rw [← Real.exp_nat_mul] at h2'
  refine le_trans ?_ h2'
  unfold pMin
  apply Real.exp_le_exp.mpr
  push_cast
  have hθle : θ ≤ θ * m := le_mul_of_one_le_right hθ0 hm1
  have hexp : ((m : ℝ) + 1) * -(2 * θ) = -(2 * (θ * m)) - 2 * θ := by ring
  rw [hexp]
  linarith

/-- The block size `2 ^ (4 * Nat.log 2 m)` lies between `m ^ 4 / 16` and `m ^ 4`. -/
lemma block_size_bounds (m : ℕ) (hm : 1 ≤ m) :
    (2 : ℝ) ^ (4 * Nat.log 2 m) ≤ (m : ℝ) ^ 4 ∧
      (m : ℝ) ^ 4 < 16 * (2 : ℝ) ^ (4 * Nat.log 2 m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hjle : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hjgt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hs_eq : (2 : ℝ) ^ (4 * Nat.log 2 m) = ((2 : ℝ) ^ Nat.log 2 m) ^ 4 := by
    rw [mul_comm, pow_mul]
  have hjle' : (2 : ℝ) ^ Nat.log 2 m ≤ m := by exact_mod_cast hjle
  have hjgt' : (m : ℝ) < 2 * (2 : ℝ) ^ Nat.log 2 m := by
    have h : (m : ℝ) < ((2 ^ (Nat.log 2 m + 1) : ℕ) : ℝ) := by exact_mod_cast hjgt
    rw [pow_succ] at h
    push_cast at h
    linarith
  constructor
  · rw [hs_eq]
    exact pow_le_pow_left₀ (by positivity) hjle' 4
  · have h : (m : ℝ) ^ 4 < (2 * (2 : ℝ) ^ Nat.log 2 m) ^ 4 :=
      pow_lt_pow_left₀ hjgt' hm0.le (by norm_num)
    rw [mul_pow] at h
    rw [hs_eq]
    norm_num at h
    linarith

/-- The numerical condition of `exists_regular_labelling`. -/
lemma regular_numeric (m K T : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (hT11 : 11 * δ * K ≤ T)
    (hT2m : 2 * m + 1 ≤ T) :
    (2 : ℝ) ^ m * (2 : ℝ) ^ m * ((Nat.choose K T : ℝ) * (2 * δ) ^ T) < 1 := by
  have hchoose := choose_mul_pow_le K T δ hδ hT11
  have hhalf : ((1 : ℝ) / 2) ^ T ≤ (1 / 2) ^ (2 * m + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hT2m
  have h5 : (2 : ℝ) ^ m * (1 / 2) ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  have h4 : (2 : ℝ) ^ m * (2 : ℝ) ^ m * (1 / 2) ^ (2 * m + 1) = 1 / 2 := by
    rw [pow_succ, two_mul, pow_add]
    calc (2 : ℝ) ^ m * (2 : ℝ) ^ m * ((1 / 2) ^ m * (1 / 2) ^ m * (1 / 2))
        = ((2 : ℝ) ^ m * (1 / 2) ^ m) * ((2 : ℝ) ^ m * (1 / 2) ^ m) * (1 / 2) := by ring
      _ = 1 / 2 := by
          rw [h5]
          norm_num
  have hMM : (0 : ℝ) ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ m := by positivity
  calc (2 : ℝ) ^ m * (2 : ℝ) ^ m * ((Nat.choose K T : ℝ) * (2 * δ) ^ T)
      ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ m * (1 / 2) ^ T := mul_le_mul_of_nonneg_left hchoose hMM
    _ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ m * (1 / 2) ^ (2 * m + 1) :=
        mul_le_mul_of_nonneg_left hhalf hMM
    _ = 1 / 2 := h4
    _ < 1 := by norm_num

/-- The numerical condition of the local lemma. -/
lemma local_lemma_numeric (L p M δ Δ : ℝ) (m D : ℕ) (hm : 1 ≤ m) (hL : 0 < L) (hM0 : 0 < M)
    (hδm : δ * m = L) (hΔdef : Δ = δ * M) (hpmin : pMin L ≤ p)
    (hD : (D : ℝ) ≤ 4 * (m : ℝ) ^ 6)
    (hg : 16 * (m : ℝ) ^ 6 * Real.exp (-(cOne L * m)) ≤ 1) :
    Real.exp (-(p * M) ^ 2 / (2 * ((m : ℝ) + 1) * Δ ^ 2)) ≤
      2 * Real.exp (-(cOne L * m)) * (1 - 2 * Real.exp (-(cOne L * m))) ^ D := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hδ : δ = L / m := by
    rw [eq_div_iff hm0.ne']
    exact hδm
  have hδ0 : 0 < δ := by
    rw [hδ]
    positivity
  have hΔ0 : 0 < Δ := by
    rw [hΔdef]
    positivity
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : ℝ, e₁ = Real.exp (-(cOne L * m)) := ⟨_, rfl⟩
  have he₁0 : 0 < e₁ := by
    rw [he₁]
    exact Real.exp_pos _
  rw [← he₁] at hg ⊢
  have hm6 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ hm1
  have he₁small : e₁ ≤ 1 / 16 := by
    have h := mul_le_mul_of_nonneg_right hm6 he₁0.le
    linarith
  have hDx : (D : ℝ) * (2 * e₁) ≤ 1 / 2 := by
    calc (D : ℝ) * (2 * e₁) ≤ 4 * (m : ℝ) ^ 6 * (2 * e₁) :=
          mul_le_mul_of_nonneg_right hD (by positivity)
      _ = 16 * (m : ℝ) ^ 6 * e₁ / 2 := by ring
      _ ≤ 1 / 2 := by linarith
  have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(2 * e₁) by linarith) D
  have hpow : (1 : ℝ) / 2 ≤ (1 - 2 * e₁) ^ D := by
    have h : (1 : ℝ) + -(2 * e₁) = 1 - 2 * e₁ := by ring
    rw [h] at hbern
    linarith
  have hexpo : cOne L * m ≤ (p * M) ^ 2 / (2 * ((m : ℝ) + 1) * Δ ^ 2) := by
    rw [le_div_iff₀ (mul_pos (mul_pos (by norm_num) (by linarith)) (pow_pos hΔ0 2))]
    have h_a : cOne L * m * (2 * ((m : ℝ) + 1) * Δ ^ 2) =
        pMin L ^ 2 * M ^ 2 * (((m : ℝ) + 1) / (2 * m)) := by
      rw [cOne, hΔdef, hδ]
      field_simp
      ring
    rw [h_a]
    have h_b : ((m : ℝ) + 1) / (2 * m) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have h_c : pMin L ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (pMin_pos L).le hpmin 2
    have hpm0 : 0 < pMin L := pMin_pos L
    calc pMin L ^ 2 * M ^ 2 * (((m : ℝ) + 1) / (2 * m)) ≤ pMin L ^ 2 * M ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left h_b (by positivity)
      _ = pMin L ^ 2 * M ^ 2 := mul_one _
      _ ≤ p ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_right h_c (by positivity)
      _ = (p * M) ^ 2 := by ring
  calc Real.exp (-(p * M) ^ 2 / (2 * ((m : ℝ) + 1) * Δ ^ 2))
      ≤ Real.exp (-(cOne L * m)) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div]
        linarith
    _ = e₁ := he₁.symm
    _ = 2 * e₁ * (1 / 2) := by ring
    _ ≤ 2 * e₁ * (1 - 2 * e₁) ^ D := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- The numerical condition on the parameter `b` of the second moment. -/
lemma second_moment_numeric (M s : ℝ) (m : ℕ) (hm : 1 ≤ m) (hM0 : 0 < M)
    (hsm : ((m : ℝ) + 1) * (s * ((m : ℝ) + 1)) ≤ 4 * (m : ℝ) ^ 6)
    (hM8 : 5 * (m : ℝ) ^ 8 ≤ M) :
    M * (((m : ℝ) + 1) * (s * ((m : ℝ) + 1)) + 1) ≤ (M / m) ^ 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [div_pow, le_div_iff₀ (by positivity)]
  have h_a : (((m : ℝ) + 1) * (s * ((m : ℝ) + 1)) + 1) * (m : ℝ) ^ 2 ≤ M := by
    have hm2 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 8 := pow_le_pow_right₀ hm1 (by norm_num)
    calc (((m : ℝ) + 1) * (s * ((m : ℝ) + 1)) + 1) * (m : ℝ) ^ 2
        ≤ (4 * (m : ℝ) ^ 6 + 1) * (m : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
      _ = 4 * (m : ℝ) ^ 8 + (m : ℝ) ^ 2 := by ring
      _ ≤ 5 * (m : ℝ) ^ 8 := by linarith
      _ ≤ M := hM8
  calc M * (((m : ℝ) + 1) * (s * ((m : ℝ) + 1)) + 1) * (m : ℝ) ^ 2
      = M * ((((m : ℝ) + 1) * (s * ((m : ℝ) + 1)) + 1) * (m : ℝ) ^ 2) := by ring
    _ ≤ M * M := mul_le_mul_of_nonneg_left h_a hM0.le
    _ = M ^ 2 := by ring

/-- The three good events have positive total probability. -/
lemma prob_numeric (L p M s t x e₁ : ℝ) (m : ℕ) (hm : 1 ≤ m) (hM : M = (2 : ℝ) ^ m)
    (hs0 : 0 < s) (hsm10 : (s * ((m : ℝ) + 1)) ^ 2 ≤ 4 * (m : ℝ) ^ 10)
    (hcT0 : 0 < cT L) (hcTp : cT L ^ 2 ≤ p ^ 2) (htdef : t = cT L * M ^ 3)
    (hxdef : x = 2 * e₁) (hx0 : 0 ≤ x) (hxhalf : x ≤ 1 / 2)
    (hj1 : 64 * (m : ℝ) ^ 10 * e₁ ≤ cT L ^ 2)
    (hj2 : 32 * (m : ℝ) ^ 11 ≤ cT L ^ 2 * 2 ^ m) :
    M * Real.exp (-(p * M) ^ 2 / (2 * (M * (s * ((m : ℝ) + 1)) ^ 2))) +
      Real.exp (-2 * t ^ 2 / (M * (M * M * (2 * (s * ((m : ℝ) + 1)))) ^ 2)) <
      (1 - x) ^ (2 ^ m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hM0 : 0 < M := by
    rw [hM]
    positivity
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = cT L ^ 2 / (8 * (m : ℝ) ^ 10) := ⟨_, rfl⟩
  have hq0 : 0 < q := by
    rw [hqdef]
    positivity
  have hq_mul : q * (8 * (m : ℝ) ^ 10) = cT L ^ 2 := by
    rw [hqdef]
    field_simp
  have hexp2 : q * M ≤ (p * M) ^ 2 / (2 * (M * (s * ((m : ℝ) + 1)) ^ 2)) := by
    rw [le_div_iff₀ (by positivity)]
    calc q * M * (2 * (M * (s * ((m : ℝ) + 1)) ^ 2))
        ≤ q * M * (2 * (M * (4 * (m : ℝ) ^ 10))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hsm10 hM0.le
      _ = (q * (8 * (m : ℝ) ^ 10)) * M ^ 2 := by ring
      _ = cT L ^ 2 * M ^ 2 := by rw [hq_mul]
      _ ≤ p ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_right hcTp (by positivity)
      _ = (p * M) ^ 2 := by ring
  have hexp3 : q * M ≤ 2 * t ^ 2 / (M * (M * M * (2 * (s * ((m : ℝ) + 1)))) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    calc q * M * (M * (M * M * (2 * (s * ((m : ℝ) + 1)))) ^ 2)
        = q * M * (4 * M ^ 5 * (s * ((m : ℝ) + 1)) ^ 2) := by ring
      _ ≤ q * M * (4 * M ^ 5 * (4 * (m : ℝ) ^ 10)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hsm10 (by positivity)
      _ = 2 * ((q * (8 * (m : ℝ) ^ 10)) * M ^ 6) := by ring
      _ = 2 * (cT L ^ 2 * M ^ 6) := by rw [hq_mul]
      _ = 2 * t ^ 2 := by
          rw [htdef]
          ring
  have he2 : Real.exp (-(p * M) ^ 2 / (2 * (M * (s * ((m : ℝ) + 1)) ^ 2))) ≤
      Real.exp (-(q * M)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    linarith
  have he3 : Real.exp (-2 * t ^ 2 / (M * (M * M * (2 * (s * ((m : ℝ) + 1)))) ^ 2)) ≤
      Real.exp (-(q * M)) := by
    apply Real.exp_le_exp.mpr
    have h_a : -2 * t ^ 2 / (M * (M * M * (2 * (s * ((m : ℝ) + 1)))) ^ 2) =
        -(2 * t ^ 2 / (M * (M * M * (2 * (s * ((m : ℝ) + 1)))) ^ 2)) := by ring
    rw [h_a]
    linarith
  have h1x := exp_neg_two_mul_le x hx0 hxhalf
  have hpowx : Real.exp (-(2 * x)) ^ (2 ^ m) ≤ (1 - x) ^ (2 ^ m) :=
    pow_le_pow_left₀ (Real.exp_pos _).le h1x _
  rw [← Real.exp_nat_mul] at hpowx
  push_cast at hpowx
  rw [← hM] at hpowx
  have h8 : 8 * e₁ ≤ q := by
    rw [hqdef, le_div_iff₀ (by positivity)]
    linarith
  have h2x : 2 * x ≤ q / 2 := by
    rw [hxdef]
    linarith
  have hqM : 2 * ((m : ℝ) + 1) ≤ q * M := by
    have h_a : q * M * (8 * (m : ℝ) ^ 10) = cT L ^ 2 * M := by
      rw [← hq_mul]
      ring
    have h_b : 32 * (m : ℝ) ^ 11 ≤ q * M * (8 * (m : ℝ) ^ 10) := by
      rw [h_a, hM]
      exact hj2
    have h_c : 4 * (m : ℝ) * (8 * (m : ℝ) ^ 10) ≤ q * M * (8 * (m : ℝ) ^ 10) := by
      calc 4 * (m : ℝ) * (8 * (m : ℝ) ^ 10) = 32 * (m : ℝ) ^ 11 := by ring
        _ ≤ q * M * (8 * (m : ℝ) ^ 10) := h_b
    have h_d : 4 * (m : ℝ) ≤ q * M := le_of_mul_le_mul_right h_c (by positivity)
    linarith
  have hexpm : M + 1 < Real.exp ((m : ℝ) + 1) := by
    have h2e : (2 : ℝ) < Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    have h_a : (2 : ℝ) ^ (m + 1) < Real.exp 1 ^ (m + 1) :=
      pow_lt_pow_left₀ h2e (by norm_num) (by omega)
    rw [← Real.exp_nat_mul, mul_one] at h_a
    push_cast at h_a
    have hM1 : 1 ≤ M := by
      rw [hM]
      exact one_le_pow₀ (by norm_num)
    have h_b : (2 : ℝ) ^ (m + 1) = 2 * M := by
      rw [hM, pow_succ]
      ring
    linarith
  have hE'0 : 0 < Real.exp (-(q * M) / 2) := Real.exp_pos _
  have hE : Real.exp (-(q * M)) = Real.exp (-(q * M) / 2) * Real.exp (-(q * M) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hhalfexp : (M + 1) * Real.exp (-(q * M) / 2) < 1 := by
    have h_a : Real.exp ((m : ℝ) + 1) ≤ Real.exp (q * M / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have h_b : Real.exp (q * M / 2) * Real.exp (-(q * M) / 2) = 1 := by
      rw [← Real.exp_add]
      have h0 : q * M / 2 + -(q * M) / 2 = 0 := by ring
      rw [h0, Real.exp_zero]
    calc (M + 1) * Real.exp (-(q * M) / 2)
        < Real.exp (q * M / 2) * Real.exp (-(q * M) / 2) :=
          mul_lt_mul_of_pos_right (lt_of_lt_of_le hexpm h_a) hE'0
      _ = 1 := h_b
  have hlast : Real.exp (-(q * M) / 2) ≤ Real.exp (M * -(2 * x)) := by
    apply Real.exp_le_exp.mpr
    have h_a := mul_le_mul_of_nonneg_left h2x hM0.le
    have h_b : M * -(2 * x) = -(M * (2 * x)) := by ring
    have h_c : -(q * M) / 2 = -(M * (q / 2)) := by ring
    rw [h_b, h_c]
    linarith
  calc M * Real.exp (-(p * M) ^ 2 / (2 * (M * (s * ((m : ℝ) + 1)) ^ 2))) +
        Real.exp (-2 * t ^ 2 / (M * (M * M * (2 * (s * ((m : ℝ) + 1)))) ^ 2))
      ≤ M * Real.exp (-(q * M)) + Real.exp (-(q * M)) :=
        add_le_add (mul_le_mul_of_nonneg_left he2 hM0.le) he3
    _ = ((M + 1) * Real.exp (-(q * M) / 2)) * Real.exp (-(q * M) / 2) := by
        rw [hE]
        ring
    _ < 1 * Real.exp (-(q * M) / 2) := mul_lt_mul_of_pos_right hhalfexp hE'0
    _ = Real.exp (-(q * M) / 2) := one_mul _
    _ ≤ Real.exp (M * -(2 * x)) := hlast
    _ ≤ (1 - x) ^ (2 ^ m) := hpowx

/-- The numerical condition of the second-moment form of Hall's condition. -/
lemma hall_numeric (L p M δ Δ θ b t : ℝ) (m : ℕ) (hm : 1 ≤ m) (hM0 : 0 < M)
    (hmM : (m : ℝ) ≤ M) (hδm : δ * m = L) (hΔdef : Δ = δ * M) (hθ : θ = 12 * δ)
    (hbdef : b = M / m) (htdef : t = cT L * M ^ 3) (hpmin : pMin L ≤ p) (hp1 : p ≤ 1)
    (hi : 16 * (290 * L ^ 2 + 2) < m * pMin L ^ 5) :
    p / 2 + (M * (((m : ℝ) + 1) * (Δ ^ 2 + M * M * θ ^ 2)) + M * M * b + t) / M ^ 3 * M <
      (p / 2) ^ 3 * M * p ^ 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hρ : (M * (((m : ℝ) + 1) * (Δ ^ 2 + M * M * θ ^ 2)) + M * M * b + t) / M ^ 3 =
      145 * ((m : ℝ) + 1) * δ ^ 2 + 1 / m + cT L := by
    rw [hΔdef, hθ, hbdef, htdef]
    field_simp
    ring
  rw [hρ]
  have hδ2 : δ ^ 2 * (m : ℝ) ^ 2 = L ^ 2 := by
    rw [← hδm]
    ring
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 145 * ((m : ℝ) + 1) * δ ^ 2 + 1 / m := ⟨_, rfl⟩
  have hRm : R * m ≤ 290 * L ^ 2 + 1 := by
    have h_a : R * m = 145 * (((m : ℝ) + 1) * δ ^ 2 * m) + 1 := by
      rw [hR]
      field_simp
    rw [h_a]
    have h_b : ((m : ℝ) + 1) * δ ^ 2 * m ≤ 2 * L ^ 2 := by
      have h_c : 0 ≤ δ ^ 2 * (m : ℝ) * ((m : ℝ) - 1) :=
        mul_nonneg (mul_nonneg (sq_nonneg δ) hm0.le) (by linarith)
      have h_d : ((m : ℝ) + 1) * δ ^ 2 * m =
          2 * (δ ^ 2 * (m : ℝ) ^ 2) - δ ^ 2 * (m : ℝ) * ((m : ℝ) - 1) := by ring
      rw [h_d, hδ2]
      linarith
    linarith
  have hcTm : 290 * L ^ 2 + 2 < cT L * m := by
    unfold cT
    linarith
  have hp5 : 16 * cT L ≤ p ^ 5 := by
    unfold cT
    have := pow_le_pow_left₀ (pMin_pos L).le hpmin 5
    linarith
  rw [← hR]
  have hkey : (m : ℝ) / 2 + R * m * M < cT L * m * M := by
    have h_b : R * m * M ≤ (290 * L ^ 2 + 1) * M := mul_le_mul_of_nonneg_right hRm hM0.le
    have h_c : (290 * L ^ 2 + 2) * M < cT L * m * M := mul_lt_mul_of_pos_right hcTm hM0
    have h_d : (290 * L ^ 2 + 2) * M = (290 * L ^ 2 + 1) * M + M := by ring
    linarith
  have hrhs : (p / 2) ^ 3 * M * p ^ 2 = p ^ 5 * M / 8 := by ring
  rw [hrhs]
  have h_d : 2 * cT L * M ≤ p ^ 5 * M / 8 := by
    have h := mul_le_mul_of_nonneg_right hp5 hM0.le
    linarith
  have h_e : (R + cT L) * M = R * M + cT L * M := by ring
  rw [h_e]
  have hkey' : 1 / 2 + R * M < cT L * M := by
    have h_f : (m : ℝ) * (1 / 2 + R * M) < m * (cT L * M) := by
      have h_g : (m : ℝ) * (1 / 2 + R * M) = (m : ℝ) / 2 + R * m * M := by ring
      have h_h : (m : ℝ) * (cT L * M) = cT L * m * M := by ring
      rw [h_g, h_h]
      exact hkey
    exact lt_of_mul_lt_mul_left h_f hm0.le
  linarith

/-- **The labelling exists under explicit conditions on `m`.** The degrees of `H` are at most
`(L / m) * 2 ^ m`. The blocks have size `2 ^ (4 * Nat.log 2 m)`, the regularity parameter is
`12 * L / m`, and the conditions say that `m` is large in terms of `L`. -/
theorem exists_labelling_of_conditions (L : ℝ) (hL : 0 < L) (m : ℕ) (h1 : 1 ≤ m)
    (h24 : 24 * L ≤ m) (hlog : 12 * Nat.log 2 m ≤ m) (h64 : 64 ≤ L * (m : ℝ) ^ 2)
    (hg : 16 * (m : ℝ) ^ 6 * Real.exp (-(cOne L * m)) ≤ 1)
    (hh : 5 * (m : ℝ) ^ 8 ≤ 2 ^ m)
    (hi : 16 * (290 * L ^ 2 + 2) < m * pMin L ^ 5)
    (hj1 : 64 * (m : ℝ) ^ 10 * Real.exp (-(cOne L * m)) ≤ cT L ^ 2)
    (hj2 : 32 * (m : ℝ) ^ 11 ≤ cT L ^ 2 * 2 ^ m)
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m)))
    (hX : ∀ x, ((H.filter (fun p => p.1 = x)).card : ℝ) ≤ L / m * 2 ^ m)
    (hY : ∀ y, ((H.filter (fun p => p.2 = y)).card : ℝ) ≤ L / m * 2 ^ m) :
    ∃ f g : (Fin m → Bool) → Fin (2 ^ m), Function.Injective f ∧ Function.Injective g ∧
      ∀ a a', (Finset.univ.filter (fun i => a i ≠ a' i)).card ≤ 1 → (f a, g a') ∉ H := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast h1
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h1
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = L / m := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    positivity
  have hδm : δ * m = L := by
    rw [hδ]
    field_simp
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (2 : ℝ) ^ m := ⟨_, rfl⟩
  have hM0 : 0 < M := by
    rw [hM]
    positivity
  -- the blocks
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = Nat.log 2 m := ⟨_, rfl⟩
  have hk : 3 * (4 * j) ≤ m := by
    rw [hj]
    omega
  have hkm : 2 * 2 ^ (4 * j) ≤ 2 ^ m := by
    have h4j : 4 * j + 1 ≤ m := by
      rw [hj]
      omega
    calc 2 * 2 ^ (4 * j) = 2 ^ (4 * j + 1) := by ring
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) h4j
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (2 : ℝ) ^ (4 * j) := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hs]
    positivity
  have hsb := block_size_bounds m h1
  rw [← hj, ← hs] at hsb
  obtain ⟨hsle, hsgt⟩ := hsb
  have hmm : ((m : ℝ) + 1) * ((m : ℝ) + 1) ≤ 4 * (m : ℝ) ^ 2 := by
    have h := mul_self_le_mul_self (show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity)
      (show (m : ℝ) + 1 ≤ 2 * m by linarith)
    calc ((m : ℝ) + 1) * ((m : ℝ) + 1) ≤ 2 * (m : ℝ) * (2 * (m : ℝ)) := h
      _ = 4 * (m : ℝ) ^ 2 := by ring
  have hsm : ((m : ℝ) + 1) * (s * ((m : ℝ) + 1)) ≤ 4 * (m : ℝ) ^ 6 := by
    calc ((m : ℝ) + 1) * (s * ((m : ℝ) + 1)) = s * (((m : ℝ) + 1) * ((m : ℝ) + 1)) := by ring
      _ ≤ (m : ℝ) ^ 4 * (4 * (m : ℝ) ^ 2) := mul_le_mul hsle hmm (by positivity) (by positivity)
      _ = 4 * (m : ℝ) ^ 6 := by ring
  have hsm5 : s * ((m : ℝ) + 1) ≤ 2 * (m : ℝ) ^ 5 := by
    calc s * ((m : ℝ) + 1) ≤ (m : ℝ) ^ 4 * (2 * m) :=
          mul_le_mul hsle (by linarith) (by positivity) (by positivity)
      _ = 2 * (m : ℝ) ^ 5 := by ring
  have hsm10 : (s * ((m : ℝ) + 1)) ^ 2 ≤ 4 * (m : ℝ) ^ 10 := by
    calc (s * ((m : ℝ) + 1)) ^ 2 ≤ (2 * (m : ℝ) ^ 5) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsm5 2
      _ = 4 * (m : ℝ) ^ 10 := by ring
  -- the degrees
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ : ℝ, Δ = δ * M := ⟨_, rfl⟩
  have hΔ0 : 0 < Δ := by
    rw [hΔdef]
    positivity
  have hdegX : ∀ x', ((Finset.univ.filter (fun y => (x', y) ∈ H)).card : ℝ) ≤ Δ := by
    intro x'
    rw [card_filter_fst_eq, hΔdef, hδ, hM]
    exact hX x'
  have hdegY : ∀ y, ((nbY H y).card : ℝ) ≤ Δ := by
    intro y
    rw [card_nbY_eq, hΔdef, hδ, hM]
    exact hY y
  -- a regular base labelling
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ, T = ⌈11 * δ * s⌉₊ + 2 * m + 1 := ⟨_, rfl⟩
  have h11 : (0 : ℝ) ≤ 11 * δ * s := by positivity
  have hT11 : 11 * δ * s ≤ T := by
    rw [hTdef]
    push_cast
    have := Nat.le_ceil (11 * δ * s)
    linarith
  have hTup : (T : ℝ) ≤ 11 * δ * s + 2 * m + 2 := by
    rw [hTdef]
    push_cast
    have := Nat.ceil_lt_add_one h11
    linarith
  have hT2m : 2 * m + 1 ≤ T := by
    rw [hTdef]
    omega
  have hcast : ((2 ^ (4 * j) : ℕ) : ℝ) = s := by
    rw [hs]
    norm_num
  have hTnum : (2 : ℝ) ^ m * (2 : ℝ) ^ m *
      ((Nat.choose (2 ^ (4 * j)) T : ℝ) * (2 * Δ / 2 ^ m) ^ T) < 1 := by
    have h2δ : 2 * Δ / 2 ^ m = 2 * δ := by
      rw [hΔdef, hM]
      field_simp
    rw [h2δ]
    exact regular_numeric m (2 ^ (4 * j)) T δ hδ0.le (by rw [hcast]; exact hT11) hT2m
  obtain ⟨φ, hφ, hcount⟩ := exists_regular_labelling hk hkm H Δ hdegY T hTnum
  have h4m : 4 * (m : ℝ) < δ * s := by
    have h_d : 64 * (m : ℝ) ^ 2 ≤ L * (m : ℝ) ^ 4 := by
      have h := mul_le_mul_of_nonneg_right h64 (sq_nonneg (m : ℝ))
      calc 64 * (m : ℝ) ^ 2 ≤ L * (m : ℝ) ^ 2 * (m : ℝ) ^ 2 := h
        _ = L * (m : ℝ) ^ 4 := by ring
    have h_g : L * (m : ℝ) ^ 4 < L * (16 * s) := mul_lt_mul_of_pos_left hsgt hL
    have h_e : 4 * (m : ℝ) * m < δ * s * m := by
      have h_f : δ * s * m = L * s := by
        rw [← hδm]
        ring
      have h_h : 4 * (m : ℝ) * m = 4 * (m : ℝ) ^ 2 := by ring
      rw [h_f, h_h]
      linarith
    exact lt_of_mul_lt_mul_right h_e hm0.le
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 12 * δ := ⟨_, rfl⟩
  have hreg : ∀ a y, rho (4 * j) φ a (nbY H y) ≤ θ := by
    intro a y
    have hc := hcount a y
    have hc' : ((Finset.univ.filter
        (fun t : Fin (4 * j) → Bool => φ (shift t a) ∈ nbY H y)).card : ℝ) + 1 ≤ T := by
      exact_mod_cast hc
    unfold rho
    rw [← hs, div_le_iff₀ hs0, hθ]
    linarith
  have hθ0 : 0 ≤ θ := by
    rw [hθ]
    positivity
  have hθm : θ * m = 12 * L := by
    rw [hθ, ← hδm]
    ring
  have hθhalf : θ ≤ 1 / 2 := by
    have h' : θ * m ≤ 1 / 2 * m := by linarith
    exact le_of_mul_le_mul_right h' hm0
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (1 - θ) ^ (m + 1) := ⟨_, rfl⟩
  have hpmin : pMin L ≤ p := by
    rw [hp]
    exact pMin_le_pow L θ m h1 hθ0 hθhalf hθm
  have hp1 : p ≤ 1 := by
    rw [hp]
    exact pow_le_one₀ (by linarith) (by linarith)
  have hcT0 : 0 < cT L := by
    unfold cT
    have := pMin_pos L
    positivity
  have hcTp : cT L ^ 2 ≤ p ^ 2 := by
    have h_a : cT L ≤ pMin L := by
      unfold cT
      have h5 : pMin L ^ 5 ≤ pMin L ^ 1 :=
        pow_le_pow_of_le_one (pMin_pos L).le (pMin_le_one L hL.le) (by norm_num)
      rw [pow_one] at h5
      linarith [pMin_pos L]
    exact pow_le_pow_left₀ hcT0.le (le_trans h_a hpmin) 2
  -- the parameter of the local lemma
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : ℝ, e₁ = Real.exp (-(cOne L * m)) := ⟨_, rfl⟩
  have he₁0 : 0 < e₁ := by
    rw [he₁]
    exact Real.exp_pos _
  have hm6 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ hm1
  have he₁small : e₁ ≤ 1 / 16 := by
    have h := mul_le_mul_of_nonneg_right hm6 he₁0.le
    rw [he₁] at h ⊢
    linarith
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = 2 * e₁ := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hxdef]
    positivity
  have hx1 : x ≤ 1 := by
    rw [hxdef]
    linarith
  have hxhalf : x ≤ 1 / 2 := by
    rw [hxdef]
    linarith
  have hxcond : Real.exp (-((1 - θ) ^ (m + 1) * 2 ^ m) ^ 2 / (2 * (m + 1) * Δ ^ 2)) ≤
      x * (1 - x) ^ ((m + 1) * (2 ^ (4 * j) * (m + 1))) := by
    rw [← hp, ← hM, hxdef, he₁]
    have hDle : (((m + 1) * (2 ^ (4 * j) * (m + 1)) : ℕ) : ℝ) ≤ 4 * (m : ℝ) ^ 6 := by
      push_cast
      rw [← hs]
      exact hsm
    exact local_lemma_numeric L p M δ Δ m _ h1 hL hM0 hδm hΔdef hpmin hDle hg
  -- the parameters of the second moment
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = M / m := ⟨_, rfl⟩
  have hb0 : 0 < b := by
    rw [hbdef]
    positivity
  have hM8 : 5 * (m : ℝ) ^ 8 ≤ M := by
    rw [hM]
    exact hh
  have hmM : (m : ℝ) ≤ M := by
    have h_a : (m : ℝ) ^ 1 ≤ (m : ℝ) ^ 8 := pow_le_pow_right₀ hm1 (by norm_num)
    rw [pow_one] at h_a
    linarith
  have hb2 : (2 : ℝ) ^ m * (((m : ℝ) + 1) * ((2 : ℝ) ^ (4 * j) * ((m : ℝ) + 1)) + 1) ≤
      b ^ 2 := by
    rw [← hM, ← hs, hbdef]
    exact second_moment_numeric M s m h1 hM0 hsm hM8
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = cT L * M ^ 3 := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    rw [htdef]
    positivity
  have hprob : (2 : ℝ) ^ m *
      Real.exp (-((1 - θ) ^ (m + 1) * 2 ^ m) ^ 2 /
        (2 * (2 ^ m * (2 ^ (4 * j) * (m + 1)) ^ 2))) +
      Real.exp (-2 * t ^ 2 / ((2 : ℝ) ^ m *
        ((2 : ℝ) ^ m * (2 : ℝ) ^ m * (2 * ((2 : ℝ) ^ (4 * j) * ((m : ℝ) + 1)))) ^ 2)) <
      (1 - x) ^ (2 ^ m) := by
    rw [← hp, ← hM, ← hs]
    have hj1' : 64 * (m : ℝ) ^ 10 * e₁ ≤ cT L ^ 2 := by
      rw [he₁]
      exact hj1
    exact prob_numeric L p M s t x e₁ m h1 hM hs0 hsm10 hcT0 hcTp htdef hxdef hx0 hxhalf
      hj1' hj2
  have hnum : (1 - θ) ^ (m + 1) / 2 +
      ((2 : ℝ) ^ m * (((m : ℝ) + 1) * (Δ ^ 2 + (2 : ℝ) ^ m * (2 : ℝ) ^ m * θ ^ 2)) +
        (2 : ℝ) ^ m * (2 : ℝ) ^ m * b + t) / ((2 : ℝ) ^ m) ^ 3 * (2 : ℝ) ^ m <
      ((1 - θ) ^ (m + 1) / 2) ^ 3 * (2 : ℝ) ^ m * ((1 - θ) ^ (m + 1)) ^ 2 := by
    rw [← hp, ← hM]
    exact hall_numeric L p M δ Δ θ b t m h1 hM0 hmM hδm hΔdef hθ hbdef htdef hpmin hp1 hi
  exact exists_labelling_of_numeric hk H φ hφ θ Δ x b t hθ0 (by linarith) hΔ0 hreg hdegX hx0
    hx1 hxcond hb0 hb2 ht0 hprob hnum

end Conditions

/- ### All large dimensions -/

section Large

lemma twelve_mul_le_two_pow (j : ℕ) (hj : 7 ≤ j) : 12 * j ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have h12 : 12 ≤ 2 ^ j := by
      calc 12 ≤ 2 ^ 7 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    calc 12 * (j + 1) = 12 * j + 12 := by ring
      _ ≤ 2 ^ j + 2 ^ j := Nat.add_le_add ih h12
      _ = 2 ^ (j + 1) := by ring

lemma twelve_mul_log_le (m : ℕ) (hm : 72 ≤ m) : 12 * Nat.log 2 m ≤ m := by
  have hpow : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
  by_cases h : 7 ≤ Nat.log 2 m
  · exact le_trans (twelve_mul_le_two_pow _ h) hpow
  · omega

lemma two_pow_eq_exp (m : ℕ) : (2 : ℝ) ^ m = Real.exp (Real.log 2 * m) := by
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-- A polynomial times a decaying exponential is eventually at most `1`. -/
lemma eventually_mul_pow_mul_exp_neg_le_one (K c : ℝ) (hK : 0 ≤ K) (hc : 0 < c) (A : ℕ) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → K * (m : ℝ) ^ A * Real.exp (-(c * m)) ≤ 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (K * (Nat.factorial (A + 1) : ℝ) / c ^ (A + 1))
  refine ⟨N + 1, fun m hm => ?_⟩
  have hNm : (N : ℝ) ≤ m := by
    have h : N ≤ m := by omega
    exact_mod_cast h
  exact mul_pow_mul_exp_neg_le_one K c hK hc A m (by omega) (le_trans hN hNm)

/-- A polynomial is eventually below `2 ^ m`. -/
lemma eventually_mul_pow_le_two_pow (K : ℝ) (hK : 0 ≤ K) (A : ℕ) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → K * (m : ℝ) ^ A ≤ 2 ^ m := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N, hN⟩ := eventually_mul_pow_mul_exp_neg_le_one K (Real.log 2) hK hlog A
  refine ⟨N, fun m hm => ?_⟩
  have h := hN m hm
  rw [two_pow_eq_exp]
  have hexp : Real.exp (-(Real.log 2 * m)) * Real.exp (Real.log 2 * m) = 1 := by
    rw [← Real.exp_add]
    simp
  have hpos : 0 < Real.exp (Real.log 2 * m) := Real.exp_pos _
  calc K * (m : ℝ) ^ A
      = K * (m : ℝ) ^ A * (Real.exp (-(Real.log 2 * m)) * Real.exp (Real.log 2 * m)) := by
        rw [hexp, mul_one]
    _ = (K * (m : ℝ) ^ A * Real.exp (-(Real.log 2 * m))) * Real.exp (Real.log 2 * m) := by
        ring
    _ ≤ 1 * Real.exp (Real.log 2 * m) := mul_le_mul_of_nonneg_right h hpos.le
    _ = Real.exp (Real.log 2 * m) := one_mul _

lemma cOne_pos (L : ℝ) (hL : 0 < L) : 0 < cOne L := by
  unfold cOne
  exact div_pos (pow_pos (pMin_pos L) 2) (mul_pos (by norm_num) (pow_pos hL 2))

lemma cT_pos (L : ℝ) : 0 < cT L := by
  unfold cT
  exact div_pos (pow_pos (pMin_pos L) 5) (by norm_num)

/-- The two conditions that compare a polynomial with `exp (-(cOne L * m))`. -/
lemma eventually_exp_conditions (L : ℝ) (hL : 0 < L) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      16 * (m : ℝ) ^ 6 * Real.exp (-(cOne L * m)) ≤ 1 ∧
      64 * (m : ℝ) ^ 10 * Real.exp (-(cOne L * m)) ≤ cT L ^ 2 := by
  have hc1 := cOne_pos L hL
  have hcT := cT_pos L
  have hcT2 : 0 < cT L ^ 2 := pow_pos hcT 2
  obtain ⟨N1, hN1⟩ := eventually_mul_pow_mul_exp_neg_le_one 16 (cOne L) (by norm_num) hc1 6
  obtain ⟨N2, hN2⟩ := eventually_mul_pow_mul_exp_neg_le_one (64 / cT L ^ 2) (cOne L)
    (div_nonneg (by norm_num) hcT2.le) hc1 10
  refine ⟨N1 + N2, fun m hm => ⟨hN1 m (by omega), ?_⟩⟩
  have h_a := hN2 m (by omega)
  have h_b : 64 * (m : ℝ) ^ 10 * Real.exp (-(cOne L * m)) =
      (64 / cT L ^ 2 * (m : ℝ) ^ 10 * Real.exp (-(cOne L * m))) * cT L ^ 2 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_cancel₀ _ hcT2.ne']
  rw [h_b]
  calc (64 / cT L ^ 2 * (m : ℝ) ^ 10 * Real.exp (-(cOne L * m))) * cT L ^ 2
      ≤ 1 * cT L ^ 2 := mul_le_mul_of_nonneg_right h_a hcT2.le
    _ = cT L ^ 2 := one_mul _

/-- The two conditions that compare a polynomial with `2 ^ m`. -/
lemma eventually_pow_conditions (L : ℝ) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      5 * (m : ℝ) ^ 8 ≤ 2 ^ m ∧ 32 * (m : ℝ) ^ 11 ≤ cT L ^ 2 * 2 ^ m := by
  have hcT := cT_pos L
  have hcT2 : 0 < cT L ^ 2 := pow_pos hcT 2
  obtain ⟨N1, hN1⟩ := eventually_mul_pow_le_two_pow 5 (by norm_num) 8
  obtain ⟨N2, hN2⟩ := eventually_mul_pow_le_two_pow (32 / cT L ^ 2)
    (div_nonneg (by norm_num) hcT2.le) 11
  refine ⟨N1 + N2, fun m hm => ⟨hN1 m (by omega), ?_⟩⟩
  have h_a := hN2 m (by omega)
  have h_b : 32 * (m : ℝ) ^ 11 = cT L ^ 2 * (32 / cT L ^ 2 * (m : ℝ) ^ 11) := by
    rw [← mul_assoc, mul_div_cancel₀ _ hcT2.ne']
  rw [h_b]
  exact mul_le_mul_of_nonneg_left h_a hcT2.le

/-- The three conditions that say that `m` is larger than a constant. -/
lemma eventually_linear_conditions (L : ℝ) (hL : 0 < L) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      24 * L ≤ m ∧ 64 ≤ L * (m : ℝ) ^ 2 ∧ 16 * (290 * L ^ 2 + 2) < m * pMin L ^ 5 := by
  have hpm : 0 < pMin L := pMin_pos L
  obtain ⟨N1, hN1⟩ := exists_nat_ge (24 * L)
  obtain ⟨N2, hN2⟩ := exists_nat_ge (64 / L)
  obtain ⟨N3, hN3⟩ := exists_nat_gt (16 * (290 * L ^ 2 + 2) / pMin L ^ 5)
  refine ⟨N1 + N2 + N3 + 1, fun m hm => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by
    have h : 1 ≤ m := by omega
    exact_mod_cast h
  have hc : ∀ N : ℕ, N ≤ m → (N : ℝ) ≤ m := fun N hNm => by exact_mod_cast hNm
  refine ⟨le_trans hN1 (hc N1 (by omega)), ?_, ?_⟩
  · have h_a : 64 / L ≤ m := le_trans hN2 (hc N2 (by omega))
    rw [div_le_iff₀ hL] at h_a
    calc (64 : ℝ) ≤ m * L := h_a
      _ = L * (m : ℝ) * 1 := by ring
      _ ≤ L * (m : ℝ) * m :=
          mul_le_mul_of_nonneg_left hm1 (mul_nonneg hL.le (le_trans zero_le_one hm1))
      _ = L * (m : ℝ) ^ 2 := by ring
  · have h_a : 16 * (290 * L ^ 2 + 2) / pMin L ^ 5 < m :=
      lt_of_lt_of_le hN3 (hc N3 (by omega))
    rwa [div_lt_iff₀ (pow_pos hpm 5)] at h_a

/-- **The labelling exists in all large dimensions.** If the degrees of `H` are at most
`(L / m) * 2 ^ m` and `m` is large in terms of `L`, there are injections `f`, `g` of the cube
with `(f a, g a') ∉ H` whenever `a`, `a'` differ in at most one coordinate. -/
theorem exists_labelling_of_large (L : ℝ) (hL : 0 < L) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ H : Finset (Fin (2 ^ m) × Fin (2 ^ m)),
      (∀ x, ((H.filter (fun p => p.1 = x)).card : ℝ) ≤ L / m * 2 ^ m) →
      (∀ y, ((H.filter (fun p => p.2 = y)).card : ℝ) ≤ L / m * 2 ^ m) →
      ∃ f g : (Fin m → Bool) → Fin (2 ^ m), Function.Injective f ∧ Function.Injective g ∧
        ∀ a a', (Finset.univ.filter (fun i => a i ≠ a' i)).card ≤ 1 → (f a, g a') ∉ H := by
  obtain ⟨N1, hN1⟩ := eventually_exp_conditions L hL
  obtain ⟨N2, hN2⟩ := eventually_pow_conditions L
  obtain ⟨N3, hN3⟩ := eventually_linear_conditions L hL
  refine ⟨72 + N1 + N2 + N3, fun m hm H hX hY => ?_⟩
  obtain ⟨hg, hj1⟩ := hN1 m (by omega)
  obtain ⟨hh, hj2⟩ := hN2 m (by omega)
  obtain ⟨h24, h64, hi⟩ := hN3 m (by omega)
  exact exists_labelling_of_conditions L hL m (by omega) h24 (twelve_mul_log_le m (by omega)) h64
    hg hh hi hj1 hj2 H hX hY

end Large

/- ### The statement for graphs -/

section Graphs

/-- **A spanning hypercube under minimum degree `(1 - C / n) * 2 ^ n`.** For every constant
`C` there is `n₀` such that every graph on `2 ^ n` vertices with `n ≥ n₀` and minimum degree
above `(1 - C / n) * 2 ^ n` contains `Qₙ`. The Sauer–Spencer theorem gives this for `C = 1/2`
and all `n`. **This is not the statement of Erdős 1035**, which asks for a constant in place of
`C / n`. -/
theorem hypercube_isContained_of_const_div_dim (C : ℝ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
      (∀ v, (G.degree v : ℝ) > (1 - C / n) * 2 ^ n) →
        (SimpleGraph.hypercube n).IsContained G := by
  obtain ⟨L, hL, hLC⟩ : ∃ L : ℝ, 0 < L ∧ 2 * C ≤ L :=
    ⟨2 * |C| + 1, by positivity, by linarith [le_abs_self C]⟩
  obtain ⟨m₀, hm₀⟩ := exists_labelling_of_large L hL
  refine ⟨m₀ + 2, fun n hn G _ hG => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : m₀ ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hlab : LabellingProperty (L / m) m := fun H hX hY => hm₀ m hm H hX hY
  refine hypercube_isContained_of_labelling (L / m) m hlab G (fun v => ?_)
  have hv := hG v
  have hcomp : C / (((m + 1 : ℕ) : ℝ)) ≤ L / m / 2 := by
    push_cast
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_right hLC hm0.le
    linarith
  have hpow : (0 : ℝ) < 2 ^ (m + 1) := by positivity
  have hle : (1 - L / m / 2) * (2 : ℝ) ^ (m + 1) ≤
      (1 - C / (((m + 1 : ℕ) : ℝ))) * 2 ^ (m + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) hpow.le
  exact lt_of_le_of_lt hle hv

end Graphs

/- ### Degrees of order `log m / m` -/

section LogDegree

/-- With `L = y / 960` and `m = exp y`, the rate `cOne L * m` of the exponential bound is at
least `15 * y`. -/
lemma fifteen_mul_le_cOne_mul_exp (y : ℝ) (hy0 : 0 < y) :
    15 * y ≤ cOne (y / 960) * Real.exp y := by
  have hexp : pMin (y / 960) ^ 2 * Real.exp y = Real.exp (9 * y / 10) := by
    unfold pMin
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have h3 := Real.pow_div_factorial_le_exp (9 * y / 10) (by positivity) 3
  have h6 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h6, div_le_iff₀ (by norm_num)] at h3
  unfold cOne
  rw [div_mul_eq_mul_div, hexp, le_div_iff₀ (by positivity)]
  have hy3 : 0 < y ^ 3 := pow_pos hy0 3
  nlinarith [h3, hy3]

/-- The conditions of `exists_labelling_of_conditions` for `L = log m / 960`. -/
lemma log_conditions (m : ℕ) (h248 : 248 ≤ m) (hy10 : 10 ≤ Real.log m)
    (hj : 8192 * (m : ℝ) ^ 12 ≤ 2 ^ m) :
    24 * (Real.log m / 960) ≤ m ∧ 64 ≤ Real.log m / 960 * (m : ℝ) ^ 2 ∧
      16 * (m : ℝ) ^ 6 * Real.exp (-(cOne (Real.log m / 960) * m)) ≤ 1 ∧
      16 * (290 * (Real.log m / 960) ^ 2 + 2) < m * pMin (Real.log m / 960) ^ 5 ∧
      64 * (m : ℝ) ^ 10 * Real.exp (-(cOne (Real.log m / 960) * m)) ≤
        cT (Real.log m / 960) ^ 2 ∧
      32 * (m : ℝ) ^ 11 ≤ cT (Real.log m / 960) ^ 2 * 2 ^ m := by
  have hm248 : (248 : ℝ) ≤ m := by exact_mod_cast h248
  have hm0 : (0 : ℝ) < m := by linarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.log m := ⟨_, rfl⟩
  rw [← hy] at hy10 ⊢
  have hy0 : 0 < y := by linarith
  have hexpy : Real.exp y = m := by
    rw [hy]
    exact Real.exp_log hm0
  have hym : y ≤ m := by
    rw [hy]
    have := Real.log_le_sub_one_of_pos hm0
    linarith
  have hpow : ∀ k : ℕ, (m : ℝ) ^ k = Real.exp (k * y) := by
    intro k
    rw [Real.exp_nat_mul, hexpy]
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = cOne (y / 960) * m := ⟨_, rfl⟩
  have hX15 : 15 * y ≤ X := by
    rw [hX, ← hexpy]
    exact fifteen_mul_le_cOne_mul_exp y hy0
  rw [← hX]
  have hp5 : pMin (y / 960) ^ 5 = Real.exp (-(y / 4)) := by
    unfold pMin
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hcT2 : cT (y / 960) ^ 2 = Real.exp (-(y / 2)) / 256 := by
    unfold cT
    rw [hp5, div_pow, ← Real.exp_nat_mul]
    congr 1
    · congr 1
      push_cast
      ring
    · norm_num
  have hexp_half : Real.exp (y / 2) ≤ m := by
    rw [← hexpy]
    exact Real.exp_le_exp.mpr (by linarith)
  have hm4 : (16384 : ℝ) ≤ (m : ℝ) ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 248) hm248 4
    norm_num at h
    linarith
  have hneg : Real.exp (-(y / 2)) * Real.exp (y / 2) = 1 := by
    rw [← Real.exp_add]
    simp
  have hposhalf : 0 < Real.exp (y / 2) := Real.exp_pos _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · have hm2 : (61504 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 248) hm248 2
      norm_num at h
      linarith
    calc (64 : ℝ) ≤ 10 / 960 * 61504 := by norm_num
      _ ≤ y / 960 * (m : ℝ) ^ 2 := mul_le_mul (by linarith) hm2 (by norm_num) (by positivity)
  · have h_a : 16 * (m : ℝ) ^ 6 ≤ (m : ℝ) ^ 10 := by
      have h10 : (m : ℝ) ^ 10 = (m : ℝ) ^ 4 * (m : ℝ) ^ 6 := by ring
      rw [h10]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc 16 * (m : ℝ) ^ 6 * Real.exp (-X) ≤ (m : ℝ) ^ 10 * Real.exp (-X) :=
          mul_le_mul_of_nonneg_right h_a (Real.exp_pos _).le
      _ = Real.exp ((10 : ℕ) * y + -X) := by rw [hpow 10, Real.exp_add]
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by push_cast; linarith)
      _ = 1 := Real.exp_zero
  · rw [hp5, ← hexpy, ← Real.exp_add]
    have h4 := Real.pow_div_factorial_le_exp (3 * y / 4) (by positivity) 4
    have h24 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [h24, div_le_iff₀ (by norm_num)] at h4
    have hE : y + -(y / 4) = 3 * y / 4 := by ring
    rw [hE]
    have hy2 : (100 : ℝ) ≤ y ^ 2 := by nlinarith
    have hy4 : 100 * y ^ 2 ≤ y ^ 4 := by
      nlinarith [mul_le_mul_of_nonneg_right hy2 (sq_nonneg y)]
    nlinarith [h4, hy2, hy4]
  · rw [hcT2, le_div_iff₀ (by norm_num)]
    have h_a : 64 * (m : ℝ) ^ 10 * 256 ≤ (m : ℝ) ^ 14 := by
      have h14 : (m : ℝ) ^ 14 = (m : ℝ) ^ 4 * (m : ℝ) ^ 10 := by ring
      rw [h14]
      have h10 : (0 : ℝ) ≤ (m : ℝ) ^ 10 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hm4 h10]
    have h_b : Real.exp (-X) * Real.exp (y / 2) ≤ Real.exp (-((14 : ℕ) * y)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by push_cast; linarith)
    have h_c : 64 * (m : ℝ) ^ 10 * Real.exp (-X) * 256 * Real.exp (y / 2) ≤ 1 := by
      calc 64 * (m : ℝ) ^ 10 * Real.exp (-X) * 256 * Real.exp (y / 2)
          = (64 * (m : ℝ) ^ 10 * 256) * (Real.exp (-X) * Real.exp (y / 2)) := by ring
        _ ≤ (m : ℝ) ^ 14 * Real.exp (-((14 : ℕ) * y)) :=
            mul_le_mul h_a h_b (by positivity) (by positivity)
        _ = 1 := by
            rw [hpow 14, ← Real.exp_add]
            simp
    have h_e : 64 * (m : ℝ) ^ 10 * Real.exp (-X) * 256 * Real.exp (y / 2) ≤
        Real.exp (-(y / 2)) * Real.exp (y / 2) := by
      rw [hneg]
      exact h_c
    exact le_of_mul_le_mul_right h_e hposhalf
  · rw [hcT2]
    have h_a : 8192 * (m : ℝ) ^ 11 * Real.exp (y / 2) ≤ 2 ^ m := by
      calc 8192 * (m : ℝ) ^ 11 * Real.exp (y / 2) ≤ 8192 * (m : ℝ) ^ 11 * m :=
            mul_le_mul_of_nonneg_left hexp_half (by positivity)
        _ = 8192 * (m : ℝ) ^ 12 := by ring
        _ ≤ 2 ^ m := hj
    have h_b : Real.exp (-(y / 2)) / 256 * (8192 * (m : ℝ) ^ 11 * Real.exp (y / 2)) =
        32 * (m : ℝ) ^ 11 * (Real.exp (-(y / 2)) * Real.exp (y / 2)) := by ring
    calc 32 * (m : ℝ) ^ 11
        = Real.exp (-(y / 2)) / 256 * (8192 * (m : ℝ) ^ 11 * Real.exp (y / 2)) := by
          rw [h_b, hneg, mul_one]
      _ ≤ Real.exp (-(y / 2)) / 256 * 2 ^ m :=
          mul_le_mul_of_nonneg_left h_a (by positivity)

/-- **The labelling exists for degrees of order `log m / m`.** If the degrees of `H` are at
most `(log m / (960 m)) * 2 ^ m` and `m` is large, there are injections `f`, `g` of the cube
with `(f a, g a') ∉ H` whenever `a`, `a'` differ in at most one coordinate. -/
theorem exists_labelling_of_log :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ H : Finset (Fin (2 ^ m) × Fin (2 ^ m)),
      (∀ x, ((H.filter (fun p => p.1 = x)).card : ℝ) ≤ Real.log m / 960 / m * 2 ^ m) →
      (∀ y, ((H.filter (fun p => p.2 = y)).card : ℝ) ≤ Real.log m / 960 / m * 2 ^ m) →
      ∃ f g : (Fin m → Bool) → Fin (2 ^ m), Function.Injective f ∧ Function.Injective g ∧
        ∀ a a', (Finset.univ.filter (fun i => a i ≠ a' i)).card ≤ 1 → (f a, g a') ∉ H := by
  obtain ⟨N1, hN1⟩ := eventually_mul_pow_le_two_pow 5 (by norm_num) 8
  obtain ⟨N2, hN2⟩ := eventually_mul_pow_le_two_pow 8192 (by norm_num) 12
  obtain ⟨N3, hN3⟩ := exists_nat_ge (Real.exp 10)
  refine ⟨248 + N1 + N2 + N3, fun m hm H hX hY => ?_⟩
  have h248 : 248 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by
    have h : 0 < m := by omega
    exact_mod_cast h
  have hy10 : 10 ≤ Real.log m := by
    rw [Real.le_log_iff_exp_le hm0]
    have h : (N3 : ℝ) ≤ m := by
      have h' : N3 ≤ m := by omega
      exact_mod_cast h'
    linarith
  have hL : 0 < Real.log m / 960 := by linarith
  obtain ⟨h24, h64, hg, hi, hj1, hj2⟩ := log_conditions m h248 hy10 (hN2 m (by omega))
  exact exists_labelling_of_conditions (Real.log m / 960) hL m (by omega) h24
    (twelve_mul_log_le m (by omega)) h64 hg (hN1 m (by omega)) hi hj1 hj2 H hX hY

/-- **A spanning hypercube under minimum degree `(1 - log n / (3840 n)) * 2 ^ n`.** There is
`n₀` such that every graph on `2 ^ n` vertices with `n ≥ n₀` and minimum degree above
`(1 - log n / (3840 * n)) * 2 ^ n` contains `Qₙ` (`log` is the natural logarithm). **This is
not the statement of Erdős 1035**, which asks for a constant in place of `log n / (3840 n)`. -/
theorem hypercube_isContained_of_log_div_dim :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
      (∀ v, (G.degree v : ℝ) > (1 - Real.log n / (3840 * n)) * 2 ^ n) →
        (SimpleGraph.hypercube n).IsContained G := by
  obtain ⟨m₀, hm₀⟩ := exists_labelling_of_log
  refine ⟨m₀ + 3, fun n hn G _ hG => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : m₀ ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hm0 : (0 : ℝ) < m := by linarith
  have hlab : LabellingProperty (Real.log m / 960 / m) m := fun H hX hY => hm₀ m hm H hX hY
  refine hypercube_isContained_of_labelling (Real.log m / 960 / m) m hlab G (fun v => ?_)
  have hv := hG v
  have hlog0 : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  have hlog : Real.log (((m + 1 : ℕ) : ℝ)) ≤ 2 * Real.log m := by
    have h1 : (((m + 1 : ℕ) : ℝ)) ≤ (m : ℝ) ^ 2 := by
      push_cast
      nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    exact_mod_cast h2
  have hcomp : Real.log (((m + 1 : ℕ) : ℝ)) / (3840 * (((m + 1 : ℕ) : ℝ))) ≤
      Real.log m / 960 / m / 2 := by
    have h_b : Real.log m / 960 / m / 2 = 2 * Real.log m / (3840 * (m : ℝ)) := by
      field_simp
      ring
    rw [h_b, div_le_div_iff₀ (by positivity) (by positivity)]
    have h_c : Real.log (((m + 1 : ℕ) : ℝ)) * (3840 * (m : ℝ)) ≤
        2 * Real.log m * (3840 * (m : ℝ)) :=
      mul_le_mul_of_nonneg_right hlog (by positivity)
    have h_d : 2 * Real.log m * (3840 * (m : ℝ)) ≤
        2 * Real.log m * (3840 * (((m + 1 : ℕ) : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      push_cast
      linarith
    linarith
  have hpow : (0 : ℝ) < 2 ^ (m + 1) := by positivity
  have hle : (1 - Real.log m / 960 / m / 2) * (2 : ℝ) ^ (m + 1) ≤
      (1 - Real.log (((m + 1 : ℕ) : ℝ)) / (3840 * (((m + 1 : ℕ) : ℝ)))) * 2 ^ (m + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) hpow.le
  exact lt_of_le_of_lt hle hv

end LogDegree

end Erdos1035Attempt

#print axioms Erdos1035Attempt.hoeffding_finite
#print axioms Erdos1035Attempt.mgf_le_of_bounded_differences
#print axioms Erdos1035Attempt.card_ge_le_of_bounded_differences
#print axioms Erdos1035Attempt.card_le_le_of_bounded_differences
#print axioms Erdos1035Attempt.card_inter_mul_card_of_disjoint
#print axioms Erdos1035Attempt.card_avoid_ge_of_local_lemma
#print axioms Erdos1035Attempt.card_forall_eval_mem
#print axioms Erdos1035Attempt.rep_injOn_nbhd
#print axioms Erdos1035Attempt.card_nbhd_le
#print axioms Erdos1035Attempt.place_injective
#print axioms Erdos1035Attempt.card_avoid_nbhd
#print axioms Erdos1035Attempt.avg_card_cand
#print axioms Erdos1035Attempt.card_few_cand_le
#print axioms Erdos1035Attempt.card_dependent_le
#print axioms Erdos1035Attempt.card_all_many_cand_ge
#print axioms Erdos1035Attempt.card_few_places_le
#print axioms Erdos1035Attempt.avg_mul_of_disjoint
#print axioms Erdos1035Attempt.abs_avg_xi_mul_le
#print axioms Erdos1035Attempt.sum_rho_inter_le
#print axioms Erdos1035Attempt.avg_sq_sum_xi_le
#print axioms Erdos1035Attempt.avg_secondMoment_le
#print axioms Erdos1035Attempt.card_large_secondMoment_le
#print axioms Erdos1035Attempt.card_mapsInto_le
#print axioms Erdos1035Attempt.exists_regular_labelling
#print axioms Erdos1035Attempt.exists_labelling_of_numeric
#print axioms Erdos1035Attempt.exists_labelling_of_conditions
#print axioms Erdos1035Attempt.exists_labelling_of_large
#print axioms Erdos1035Attempt.hypercube_isContained_of_labelling
#print axioms Erdos1035Attempt.hypercube_isContained_of_const_div_dim
#print axioms Erdos1035Attempt.exists_labelling_of_log
#print axioms Erdos1035Attempt.hypercube_isContained_of_log_div_dim
