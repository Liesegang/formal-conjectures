import FormalConjectures.ErdosProblems.«1035»

/-!
# Erdős Problem 1035 — Lean-verified partial results

The Formal Conjectures statement `Erdos1035.erdos_1035` asks for a constant `c > 0` such that
every graph on `2 ^ n` vertices with minimum degree `> (1 - c) * 2 ^ n` contains the hypercube
`Qₙ`.  **This file does not prove that statement, nor its negation: the problem stays open.**

What is proved here (no `sorry`, standard axioms only):

* `Erdos1035Attempt.exists_packing` — the Sauer–Spencer packing theorem: two graphs on the same
  number `N` of vertices with maximum degrees `d₁`, `d₂` and `2 * d₁ * d₂ < N` can be packed.
* `Erdos1035Attempt.erdos_1035_inv_dim` — the statement of the problem with the constant `c`
  replaced by `1 / (2 * n)`.
* `Erdos1035Attempt.erdos_1035_bounded` — for every `n₀` there is a constant `c > 0` that works
  for all `n ≤ n₀`.
* `Erdos1035Attempt.erdos_1035_iff_eventually` — the problem is equivalent to its
  "for all large `n`" form, so small `n` are never an obstruction.
* `Erdos1035Attempt.erdos_1035_const_le` — any constant that works for all `n` satisfies
  `c ≤ 3 / 8` (witness: `K₈ - (C₃ ⊔ C₅)` contains no `Q₃`).
* `Erdos1035Attempt.erdos_1035_eventual_const_le` — any constant that works for all large `n`
  satisfies `c ≤ 1 / 2` (witness: unbalanced complete bipartite graphs).
* `Erdos1035Attempt.threshold_three` — for `n = 3` the exact minimum-degree threshold is `6`.
* `Erdos1035Attempt.erdos_1035_of_labelling` — a reduction: the statement of the problem follows
  from `Erdos1035Attempt.LabellingProperty δ m` for one `δ > 0` and all large `m`. The labelling
  property is a statement about bipartite graphs of bounded degree; it is **not** proved here.
* `Erdos1035Attempt.labellingProperty_of_small` — the labelling property holds when
  `4 * (m + 1) * δ < 1`. So the property is true for densities of order `1 / m`; a fixed
  `δ > 0` and all large `m`, as the reduction needs, is not reached.
-/

open SimpleGraph

namespace Erdos1035Attempt

/- ### The Sauer–Spencer packing theorem -/

/-- **Sauer–Spencer.** If `G₁` and `G₂` live on vertex sets of the same size `N`, have maximum
degrees at most `d₁` and `d₂`, and `2 * d₁ * d₂ < N`, then there is a bijection of the vertex sets
that maps no edge of `G₁` onto an edge of `G₂`. -/
theorem exists_packing {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : V ≃ W) (d₁ d₂ : ℕ) (h₁ : ∀ v, G₁.degree v ≤ d₁) (h₂ : ∀ w, G₂.degree w ≤ d₂)
    (hN : 2 * d₁ * d₂ < Fintype.card V) :
    ∃ σ : V ≃ W, ∀ a b, G₁.Adj a b → ¬ G₂.Adj (σ a) (σ b) := by
  -- the set of (ordered) conflicts of a bijection
  let conf : (V ≃ W) → Finset (V × V) := fun σ =>
    Finset.univ.filter (fun p => G₁.Adj p.1 p.2 ∧ G₂.Adj (σ p.1) (σ p.2))
  obtain ⟨σ, -, hσ⟩ := Finset.exists_min_image (Finset.univ : Finset (V ≃ W))
    (fun σ => (conf σ).card) ⟨e, Finset.mem_univ e⟩
  refine ⟨σ, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨u, v, huv, huv'⟩ := hcon
  -- the two sets of vertices that must not be swapped with `u`
  let S1 : Finset V :=
    (G₁.neighborFinset u).biUnion (fun x => (G₂.neighborFinset (σ x)).image σ.symm)
  let S2 : Finset V :=
    (G₂.neighborFinset (σ u)).biUnion (fun z => G₁.neighborFinset (σ.symm z))
  have hS1 : S1.card ≤ d₁ * d₂ := by
    calc S1.card
        ≤ ∑ x ∈ G₁.neighborFinset u, ((G₂.neighborFinset (σ x)).image σ.symm).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ G₁.neighborFinset u, d₂ :=
          Finset.sum_le_sum (fun x _ => Finset.card_image_le.trans (h₂ (σ x)))
      _ = (G₁.neighborFinset u).card * d₂ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ d₁ * d₂ := Nat.mul_le_mul_right _ (h₁ u)
  have hS2 : S2.card ≤ d₁ * d₂ := by
    calc S2.card
        ≤ ∑ z ∈ G₂.neighborFinset (σ u), (G₁.neighborFinset (σ.symm z)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ G₂.neighborFinset (σ u), d₁ :=
          Finset.sum_le_sum (fun z _ => h₁ (σ.symm z))
      _ = (G₂.neighborFinset (σ u)).card * d₁ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ d₂ * d₁ := Nat.mul_le_mul_right _ (h₂ (σ u))
      _ = d₁ * d₂ := Nat.mul_comm _ _
  have hu1 : u ∈ S1 := by
    refine Finset.mem_biUnion.mpr ⟨v, (G₁.mem_neighborFinset u v).mpr huv, ?_⟩
    exact Finset.mem_image.mpr
      ⟨σ u, (G₂.mem_neighborFinset (σ v) (σ u)).mpr huv'.symm, σ.symm_apply_apply u⟩
  have hu2 : u ∈ S2 := by
    refine Finset.mem_biUnion.mpr ⟨σ v, (G₂.mem_neighborFinset (σ u) (σ v)).mpr huv', ?_⟩
    rw [σ.symm_apply_apply]
    exact (G₁.mem_neighborFinset v u).mpr huv.symm
  have hcard : (insert v (S1 ∪ S2)).card < Fintype.card V := by
    have h3 : (S1 ∪ S2).card + (S1 ∩ S2).card = S1.card + S2.card :=
      Finset.card_union_add_card_inter S1 S2
    have h4 : 1 ≤ (S1 ∩ S2).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨hu1, hu2⟩⟩
    have h5 : (insert v (S1 ∪ S2)).card ≤ (S1 ∪ S2).card + 1 := Finset.card_insert_le _ _
    have h6 : 2 * (d₁ * d₂) < Fintype.card V := by rw [← Nat.mul_assoc]; exact hN
    omega
  obtain ⟨w, hw⟩ : ∃ w, w ∉ insert v (S1 ∪ S2) := by
    by_contra hall
    push Not at hall
    rw [Finset.eq_univ_of_forall hall, Finset.card_univ] at hcard
    exact lt_irrefl _ hcard
  rw [Finset.mem_insert, Finset.mem_union, not_or, not_or] at hw
  obtain ⟨hwv, hw1, hw2⟩ := hw
  have key1 : ∀ x, G₁.Adj u x → ¬ G₂.Adj (σ x) (σ w) := by
    intro x hx hadj
    apply hw1
    refine Finset.mem_biUnion.mpr ⟨x, (G₁.mem_neighborFinset u x).mpr hx, ?_⟩
    exact Finset.mem_image.mpr
      ⟨σ w, (G₂.mem_neighborFinset (σ x) (σ w)).mpr hadj, σ.symm_apply_apply w⟩
  have key2 : ∀ y, G₁.Adj w y → ¬ G₂.Adj (σ u) (σ y) := by
    intro y hy hadj
    apply hw2
    refine Finset.mem_biUnion.mpr ⟨σ y, (G₂.mem_neighborFinset (σ u) (σ y)).mpr hadj, ?_⟩
    rw [σ.symm_apply_apply]
    exact (G₁.mem_neighborFinset y w).mpr hy.symm
  -- swap `u` and `w`
  let τ : V ≃ W := (Equiv.swap u w).trans σ
  have hτu : τ u = σ w := by simp [τ]
  have hτw : τ w = σ u := by simp [τ]
  have hτo : ∀ a, a ≠ u → a ≠ w → τ a = σ a := by
    intro a h1 h2
    simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hsub : conf τ ⊆ conf σ := by
    rintro ⟨a, b⟩ hp
    simp only [conf, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    obtain ⟨hadj, hadj2⟩ := hp
    refine ⟨hadj, ?_⟩
    by_cases hau : a = u
    · by_cases hbw : b = w
      · rw [hau, hbw] at hadj2 ⊢
        rw [hτu, hτw] at hadj2
        exact hadj2.symm
      · have hbu : b ≠ u := fun hbu => G₁.ne_of_adj hadj (hau.trans hbu.symm)
        rw [hau] at hadj hadj2
        rw [hτu, hτo b hbu hbw] at hadj2
        exact absurd hadj2.symm (key1 b hadj)
    · by_cases haw : a = w
      · by_cases hbu : b = u
        · rw [haw, hbu] at hadj2 ⊢
          rw [hτw, hτu] at hadj2
          exact hadj2.symm
        · have hbw : b ≠ w := fun hbw => G₁.ne_of_adj hadj (haw.trans hbw.symm)
          rw [haw] at hadj hadj2
          rw [hτw, hτo b hbu hbw] at hadj2
          exact absurd hadj2 (key2 b hadj)
      · by_cases hbu : b = u
        · rw [hbu] at hadj hadj2
          rw [hτo a hau haw, hτu] at hadj2
          exact absurd hadj2 (key1 a hadj.symm)
        · by_cases hbw : b = w
          · rw [hbw] at hadj hadj2
            rw [hτo a hau haw, hτw] at hadj2
            exact absurd hadj2.symm (key2 a hadj.symm)
          · rw [hτo a hau haw, hτo b hbu hbw] at hadj2
            exact hadj2
  have hmem : (u, v) ∈ conf σ := by
    simp only [conf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨huv, huv'⟩
  have hnmem : (u, v) ∉ conf τ := by
    simp only [conf, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    intro _
    have hvu : v ≠ u := (G₁.ne_of_adj huv).symm
    rw [hτu, hτo v hvu (Ne.symm hwv)]
    exact fun h => key1 v huv h.symm
  have hlt : (conf τ).card < (conf σ).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hnmem (h ▸ hmem)⟩)
  exact absurd (hσ τ (Finset.mem_univ τ)) (not_le.mpr hlt)

/- ### Basic facts about the hypercube -/

/-- Two adjacent vertices of the hypercube differ by flipping one coordinate. -/
lemma exists_flip_of_adj {n : ℕ} {u v : Fin n → Bool} (h : (hypercube n).Adj u v) :
    ∃ i, v = Function.update u i (!u i) := by
  rw [hypercube_adj, Finset.card_eq_one] at h
  obtain ⟨i, hi⟩ := h
  refine ⟨i, ?_⟩
  have key : ∀ j, u j ≠ v j ↔ j = i := by
    intro j
    have := Finset.ext_iff.mp hi j
    simpa using this
  funext j
  by_cases hj : j = i
  · have h1 : u j ≠ v j := (key j).mpr hj
    rw [hj] at h1 ⊢
    rw [Function.update_self]
    cases hu : u i <;> cases hv : v i <;> simp_all
  · have h1 : ¬ u j ≠ v j := fun h => hj ((key j).mp h)
    rw [Function.update_of_ne hj]
    exact (not_not.mp h1).symm

/-- Flipping one coordinate gives a neighbour in the hypercube. -/
lemma hypercube_adj_flip {n : ℕ} (v : Fin n → Bool) (i : Fin n) :
    (hypercube n).Adj v (Function.update v i (!v i)) := by
  rw [hypercube_adj]
  have : (Finset.univ.filter (fun j => v j ≠ Function.update v i (!v i) j)) = {i} := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [this, Finset.card_singleton]

/-- Every vertex of `Qₙ` has degree at most `n`. -/
lemma hypercube_degree_le (n : ℕ) (v : Fin n → Bool) : (hypercube n).degree v ≤ n := by
  have hsub : (hypercube n).neighborFinset v ⊆
      Finset.univ.image (fun i : Fin n => Function.update v i (!v i)) := by
    intro w hw
    rw [mem_neighborFinset] at hw
    obtain ⟨i, rfl⟩ := exists_flip_of_adj hw
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  calc (hypercube n).degree v
      = ((hypercube n).neighborFinset v).card := rfl
    _ ≤ (Finset.univ.image (fun i : Fin n => Function.update v i (!v i))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    _ = n := by simp

/- ### The `c = Θ(1/n)` bound -/

/-- If the complement of `G` has maximum degree at most `d` and `2 * n * d < 2 ^ n`, then `G`
contains a spanning hypercube `Qₙ`. -/
theorem hypercube_isContained_of_compl_degree (n : ℕ) (G : SimpleGraph (Fin (2 ^ n)))
    [DecidableRel G.Adj] (d : ℕ) (hd : ∀ v, Gᶜ.degree v ≤ d) (h : 2 * n * d < 2 ^ n) :
    (hypercube n).IsContained G := by
  have hcard : Fintype.card (Fin n → Bool) = Fintype.card (Fin (2 ^ n)) := by simp
  have hN : 2 * n * d < Fintype.card (Fin n → Bool) := by
    rw [hcard, Fintype.card_fin]; exact h
  obtain ⟨σ, hσ⟩ := exists_packing (hypercube n) Gᶜ (Fintype.equivOfCardEq hcard) n d
    (hypercube_degree_le n) hd hN
  refine ⟨⟨⟨σ, ?_⟩, σ.injective⟩⟩
  intro a b hab
  by_contra hG
  exact hσ a b hab ((compl_adj _ _ _).mpr
    ⟨fun heq => (hypercube n).ne_of_adj hab (σ.injective heq), hG⟩)

/-- The same bound stated through the degrees of `G`:
if `2 * n * (2 ^ n - 1 - deg v) < 2 ^ n` for every vertex `v`, then `Qₙ ⊑ G`. -/
theorem hypercube_isContained_of_degree (n : ℕ) (G : SimpleGraph (Fin (2 ^ n)))
    [DecidableRel G.Adj] (h : ∀ v, 2 * n * (2 ^ n - 1 - G.degree v) < 2 ^ n) :
    (hypercube n).IsContained G := by
  have : Nonempty (Fin (2 ^ n)) := ⟨⟨0, Nat.pos_of_ne_zero (by positivity)⟩⟩
  obtain ⟨v, hv⟩ := Gᶜ.exists_maximal_degree_vertex
  refine hypercube_isContained_of_compl_degree n G Gᶜ.maxDegree
    (fun w => Gᶜ.degree_le_maxDegree w) ?_
  rw [hv, degree_compl, Fintype.card_fin]
  exact h v

/-- **Erdős 1035 with `c` replaced by `1 / (2 n)`.** Every graph on `2 ^ n` vertices with
minimum degree `> (1 - 1 / (2 n)) * 2 ^ n` contains the hypercube `Qₙ`. -/
theorem erdos_1035_inv_dim (n : ℕ) (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj]
    (h : ∀ v, (G.degree v : ℝ) > (1 - 1 / (2 * (n : ℝ))) * 2 ^ n) :
    (hypercube n).IsContained G := by
  apply hypercube_isContained_of_degree
  intro v
  have hlt : G.degree v < 2 ^ n := by
    have := G.degree_lt_card_verts v
    rwa [Fintype.card_fin] at this
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : (2 * (n : ℝ)) * ((2 : ℝ) ^ n - G.degree v) < 2 ^ n := by
      have h2 := h v
      have h3 : (1 - 1 / (2 * (n : ℝ))) * 2 ^ n = 2 ^ n - 2 ^ n / (2 * (n : ℝ)) := by
        field_simp
      rw [h3] at h2
      have h4 : (2 : ℝ) ^ n / (2 * (n : ℝ)) > 2 ^ n - G.degree v := by linarith
      have h5 : (2 * (n : ℝ)) * ((2 : ℝ) ^ n / (2 * (n : ℝ))) = 2 ^ n := by
        field_simp
      calc (2 * (n : ℝ)) * ((2 : ℝ) ^ n - G.degree v)
          < (2 * (n : ℝ)) * ((2 : ℝ) ^ n / (2 * (n : ℝ))) :=
            mul_lt_mul_of_pos_left h4 (by positivity)
        _ = 2 ^ n := h5
    have h6 : ((2 * n * (2 ^ n - 1 - G.degree v) : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) := by
      have h7 : ((2 ^ n - 1 - G.degree v : ℕ) : ℝ) ≤ (2 : ℝ) ^ n - G.degree v := by
        have : 2 ^ n - 1 - G.degree v ≤ 2 ^ n - G.degree v := by omega
        calc ((2 ^ n - 1 - G.degree v : ℕ) : ℝ) ≤ ((2 ^ n - G.degree v : ℕ) : ℝ) := by
              exact_mod_cast this
          _ = (2 : ℝ) ^ n - G.degree v := by
              rw [Nat.cast_sub hlt.le]; push_cast; ring
      push_cast
      calc (2 * (n : ℝ)) * ((2 ^ n - 1 - G.degree v : ℕ) : ℝ)
          ≤ (2 * (n : ℝ)) * ((2 : ℝ) ^ n - G.degree v) :=
            mul_le_mul_of_nonneg_left h7 (by positivity)
        _ < 2 ^ n := h1
    exact_mod_cast h6

/- ### Small `n` are never an obstruction -/

/-- For every bound `n₀` there is a constant `c > 0` for which the statement of Erdős 1035 holds
for all `n ≤ n₀`. -/
theorem erdos_1035_bounded (n₀ : ℕ) :
    ∃ c > 0, ∀ n ≤ n₀, ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
      (∀ v, (G.degree v : ℝ) > (1 - c) * 2 ^ n) →
        (SimpleGraph.hypercube n).IsContained G := by
  refine ⟨1 / (2 * ((n₀ : ℝ) + 1)), by positivity, ?_⟩
  intro n hn G _ h
  apply erdos_1035_inv_dim
  intro v
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · -- `n = 0`: the hypothesis is contradictory
    exfalso
    have hlt : G.degree v < 1 := by simp
    have hdeg : G.degree v = 0 := by omega
    have h2 := h v
    rw [hdeg] at h2
    have h3 : (1 : ℝ) / (2 * ((n₀ : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
      linarith
    simp only [pow_zero, mul_one, Nat.cast_zero] at h2
    linarith
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hpos
    have hle : (n : ℝ) ≤ (n₀ : ℝ) + 1 := by
      have : (n : ℝ) ≤ n₀ := by exact_mod_cast hn
      linarith
    have h3 : (1 : ℝ) / (2 * ((n₀ : ℝ) + 1)) ≤ 1 / (2 * (n : ℝ)) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    have h4 : (0 : ℝ) < 2 ^ n := by positivity
    have h5 : (1 - 1 / (2 * (n : ℝ))) * 2 ^ n ≤ (1 - 1 / (2 * ((n₀ : ℝ) + 1))) * 2 ^ n := by
      apply mul_le_mul_of_nonneg_right _ h4.le
      linarith
    exact lt_of_le_of_lt h5 (h v)

/-- The statement of Erdős 1035 is equivalent to its eventual form: it suffices to find a
constant that works for all sufficiently large `n`. -/
theorem erdos_1035_iff_eventually :
    (∃ c > 0, ∀ n : ℕ, ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
      (∀ v, (G.degree v : ℝ) > (1 - c) * 2 ^ n) →
        (SimpleGraph.hypercube n).IsContained G) ↔
    (∃ c > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
      (∀ v, (G.degree v : ℝ) > (1 - c) * 2 ^ n) →
        (SimpleGraph.hypercube n).IsContained G) := by
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, 0, fun n _ G _ hG => h n G hG⟩
  · rintro ⟨c, hc, n₀, h⟩
    obtain ⟨c', hc', h'⟩ := erdos_1035_bounded n₀
    refine ⟨min c c', lt_min hc hc', ?_⟩
    intro n G _ hG
    have h4 : (0 : ℝ) < 2 ^ n := by positivity
    rcases le_total n₀ n with hn | hn
    · apply h n hn G
      intro v
      have : (1 - c) * 2 ^ n ≤ (1 - min c c') * 2 ^ n := by
        apply mul_le_mul_of_nonneg_right _ h4.le
        have := min_le_left c c'
        linarith
      exact lt_of_le_of_lt this (hG v)
    · apply h' n hn G
      intro v
      have : (1 - c') * 2 ^ n ≤ (1 - min c c') * 2 ^ n := by
        apply mul_le_mul_of_nonneg_right _ h4.le
        have := min_le_right c c'
        linarith
      exact lt_of_le_of_lt this (hG v)

/-- The left-hand side of `erdos_1035_iff_eventually` is the Formal Conjectures statement,
verbatim. -/
example :
    (∃ c > 0, ∀ n : ℕ, ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
      (∀ v, (G.degree v : ℝ) > (1 - c) * 2 ^ n) →
        (SimpleGraph.hypercube n).IsContained G) = type_of% @Erdos1035.erdos_1035 := rfl

/- ### Upper bound `1 / 2` for the eventual constant -/

/-- The complete bipartite graph on `Fin N` with sides `{a | a < m}` and `{a | m ≤ a}`. -/
def splitGraph (N m : ℕ) : SimpleGraph (Fin N) where
  Adj a b := (a.val < m ∧ m ≤ b.val) ∨ (b.val < m ∧ m ≤ a.val)
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := by omega

instance (N m : ℕ) : DecidableRel (splitGraph N m).Adj :=
  fun a b => inferInstanceAs (Decidable ((a.val < m ∧ m ≤ b.val) ∨ (b.val < m ∧ m ≤ a.val)))

/-- If `2 * m ≤ N`, every vertex of `splitGraph N m` has degree at least `m`. -/
lemma splitGraph_degree_ge (N m : ℕ) (hm : 2 * m ≤ N) (v : Fin N) :
    m ≤ (splitGraph N m).degree v := by
  have key : (Finset.univ : Finset (Fin m)).card ≤ ((splitGraph N m).neighborFinset v).card := by
    by_cases hv : v.val < m
    · apply Finset.card_le_card_of_injOn
        (fun j : Fin m => (⟨m + j.val, by have := j.isLt; omega⟩ : Fin N))
      · intro j _
        rw [Finset.mem_coe, mem_neighborFinset]
        exact Or.inl ⟨hv, Nat.le_add_right _ _⟩
      · intro j _ j' _ h
        simp only [Fin.mk.injEq] at h
        exact Fin.ext (by omega)
    · apply Finset.card_le_card_of_injOn
        (fun j : Fin m => (⟨j.val, by have := j.isLt; omega⟩ : Fin N))
      · intro j _
        rw [Finset.mem_coe, mem_neighborFinset]
        exact Or.inr ⟨j.isLt, by omega⟩
      · intro j _ j' _ h
        simp only [Fin.mk.injEq] at h
        exact Fin.ext h
  simpa using key

/-- The unbalanced complete bipartite graph with sides `2 ^ k - 1` and `2 ^ k + 1` contains no
spanning hypercube: `Q_{k+1}` has a perfect matching, so both sides of any bipartition of a host
must have the same size. -/
lemma splitGraph_not_isContained (k : ℕ) :
    ¬ (hypercube (k + 1)).IsContained (splitGraph (2 ^ (k + 1)) (2 ^ k - 1)) := by
  rintro ⟨f⟩
  let φ : (Fin (k + 1) → Bool) → (Fin (k + 1) → Bool) := fun x => Function.update x 0 (!x 0)
  have hφφ : ∀ x, φ (φ x) = x := by
    intro x
    simp [φ]
  have hadj : ∀ x, (splitGraph (2 ^ (k + 1)) (2 ^ k - 1)).Adj (f x) (f (φ x)) :=
    fun x => f.toHom.map_adj (hypercube_adj_flip x 0)
  let S : Finset (Fin (k + 1) → Bool) := Finset.univ.filter (fun x => (f x).val < 2 ^ k - 1)
  have hS : ∀ x, x ∈ S ↔ (f x).val < 2 ^ k - 1 := by
    intro x
    simp [S]
  have hSle : S.card ≤ 2 ^ k - 1 := by
    have h1 : S.card ≤ (Finset.range (2 ^ k - 1)).card := by
      apply Finset.card_le_card_of_injOn (fun x => (f x).val)
      · intro x hx
        rw [Finset.mem_coe] at hx
        rw [Finset.mem_coe, Finset.mem_range]
        exact (hS x).mp hx
      · intro x _ y _ hxy
        exact f.injective (Fin.ext hxy)
    simpa using h1
  have hSc : S.card = Sᶜ.card := by
    apply Finset.card_nbij' φ φ
    · intro x hx
      have h1 : (_ ∧ _) ∨ (_ ∧ _) := hadj x
      rw [Finset.mem_coe, hS] at hx
      rw [Finset.mem_coe, Finset.mem_compl, hS]
      omega
    · intro x hx
      have h1 : (_ ∧ _) ∨ (_ ∧ _) := hadj x
      rw [Finset.mem_coe, Finset.mem_compl, hS] at hx
      rw [Finset.mem_coe, hS]
      omega
    · intro x _
      exact hφφ x
    · intro x _
      exact hφφ x
  have htot : S.card + Sᶜ.card = 2 ^ (k + 1) := by
    rw [Finset.card_add_card_compl]
    simp
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  omega

/-- **The eventual constant is at most `1 / 2`.** If `c` works for all `n ≥ n₀`, then
`c ≤ 1 / 2`. -/
theorem erdos_1035_eventual_const_le (c : ℝ) (n₀ : ℕ)
    (h : ∀ n ≥ n₀, ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
      (∀ v, (G.degree v : ℝ) > (1 - c) * 2 ^ n) → (SimpleGraph.hypercube n).IsContained G) :
    c ≤ 1 / 2 := by
  by_contra hc
  push Not at hc
  have hpos : 0 < 2 * c - 1 := by linarith
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (1 / (2 * c - 1)) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨k, hkn, hk⟩ : ∃ k, n₀ ≤ k ∧ 1 / (2 * c - 1) < (2 : ℝ) ^ k :=
    ⟨max k₀ n₀, le_max_right _ _,
      lt_of_lt_of_le hk₀ (pow_le_pow_right₀ one_le_two (le_max_left _ _))⟩
  have h1 : 1 < (2 * c - 1) * 2 ^ k := by
    rw [div_lt_iff₀ hpos] at hk
    linarith
  refine splitGraph_not_isContained k (h (k + 1) (by omega) _ ?_)
  intro v
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hdeg := splitGraph_degree_ge (2 ^ (k + 1)) (2 ^ k - 1) (by omega) v
  have hcast : ((2 ^ k - 1 : ℕ) : ℝ) ≤ (splitGraph (2 ^ (k + 1)) (2 ^ k - 1)).degree v := by
    exact_mod_cast hdeg
  have h2 : ((2 ^ k - 1 : ℕ) : ℝ) = 2 ^ k - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    ring
  have h3 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
  rw [h3]
  rw [h2] at hcast
  nlinarith

/- ### Upper bound `3 / 8` for the constant: `K₈ - (C₃ ⊔ C₅)` contains no `Q₃` -/

/-- The graph `K₈ - (C₃ ⊔ C₅)` on `Fin (2 ^ 3)`: the vertices `0, 1, 2` are pairwise
non-adjacent, each of `3, …, 7` is non-adjacent to its two cyclic neighbours, and all other pairs
are adjacent. It is `5`-regular. -/
def G3 : SimpleGraph (Fin (2 ^ 3)) where
  Adj a b := a ≠ b ∧ ¬ (a.val < 3 ∧ b.val < 3) ∧
    ¬ (3 ≤ a.val ∧ 3 ≤ b.val ∧
      ((a.val - 3 + 1) % 5 = b.val - 3 ∨ (b.val - 3 + 1) % 5 = a.val - 3))
  symm.symm _ _ h :=
    ⟨h.1.symm, fun h' => h.2.1 ⟨h'.2, h'.1⟩, fun h' => h.2.2 ⟨h'.2.1, h'.1, h'.2.2.symm⟩⟩
  loopless.irrefl _ h := h.1 rfl

instance : DecidableRel G3.Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ ¬ (a.val < 3 ∧ b.val < 3) ∧
    ¬ (3 ≤ a.val ∧ 3 ≤ b.val ∧
      ((a.val - 3 + 1) % 5 = b.val - 3 ∨ (b.val - 3 + 1) % 5 = a.val - 3))))

lemma G3_degree : ∀ v, G3.degree v = 5 := by
  have h : ∀ v : Fin (2 ^ 3), (Finset.univ.filter (fun w => G3.Adj v w)).card = 5 := by
    decide +kernel
  intro v
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  exact h v

/-- There is no way to place the eight vertices of `Q₃` injectively in `G3` so that all twelve
edges of `Q₃` become edges of `G3`. The vertices are placed in the order
`000, 100, 010, 110, 001, 101, 011, 111`. -/
lemma G3_no_cube : ∀ a b : Fin (2 ^ 3), G3.Adj a b →
    ∀ c, G3.Adj a c → c ≠ b →
    ∀ d, G3.Adj b d → G3.Adj c d → d ≠ a →
    ∀ e, G3.Adj a e → e ≠ b → e ≠ c → e ≠ d →
    ∀ f, G3.Adj b f → G3.Adj e f → f ≠ a → f ≠ c → f ≠ d →
    ∀ g, G3.Adj c g → G3.Adj e g → g ≠ a → g ≠ b → g ≠ d → g ≠ f →
    ∀ h, G3.Adj d h → G3.Adj f h → G3.Adj g h → h ≠ a → h ≠ b → h ≠ c → h ≠ e → False := by
  -- a finite backtracking search, evaluated by the kernel; the nested statement needs a
  -- larger instance-synthesis budget than the default
  set_option synthInstance.maxSize 100000 in
  set_option synthInstance.maxHeartbeats 0 in
  decide +kernel

lemma cube3_adj0 : ∀ a b c : Bool, (hypercube 3).Adj ![a, b, c] ![!a, b, c] := by decide
lemma cube3_adj1 : ∀ a b c : Bool, (hypercube 3).Adj ![a, b, c] ![a, !b, c] := by decide
lemma cube3_adj2 : ∀ a b c : Bool, (hypercube 3).Adj ![a, b, c] ![a, b, !c] := by decide

/-- `K₈ - (C₃ ⊔ C₅)` contains no copy of `Q₃`. -/
theorem G3_not_isContained : ¬ (hypercube 3).IsContained G3 := by
  rintro ⟨f⟩
  have adj0 : ∀ a b c : Bool, G3.Adj (f ![a, b, c]) (f ![!a, b, c]) :=
    fun a b c => f.toHom.map_adj (cube3_adj0 a b c)
  have adj1 : ∀ a b c : Bool, G3.Adj (f ![a, b, c]) (f ![a, !b, c]) :=
    fun a b c => f.toHom.map_adj (cube3_adj1 a b c)
  have adj2 : ∀ a b c : Bool, G3.Adj (f ![a, b, c]) (f ![a, b, !c]) :=
    fun a b c => f.toHom.map_adj (cube3_adj2 a b c)
  have ne : ∀ {x y : Fin 3 → Bool}, x ≠ y → f x ≠ f y := fun hxy => f.injective.ne hxy
  exact G3_no_cube (f ![false, false, false]) (f ![true, false, false]) (adj0 false false false)
    (f ![false, true, false]) (adj1 false false false) (ne (by decide))
    (f ![true, true, false]) (adj1 true false false) (adj0 false true false) (ne (by decide))
    (f ![false, false, true]) (adj2 false false false)
      (ne (by decide)) (ne (by decide)) (ne (by decide))
    (f ![true, false, true]) (adj2 true false false) (adj0 false false true)
      (ne (by decide)) (ne (by decide)) (ne (by decide))
    (f ![false, true, true]) (adj2 false true false) (adj1 false false true)
      (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide))
    (f ![true, true, true]) (adj2 true true false) (adj1 true false true) (adj0 false true true)
      (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide))

/-- **The constant is at most `3 / 8`.** If `c` works for every `n`, then `c ≤ 3 / 8`:
the `5`-regular graph `K₈ - (C₃ ⊔ C₅)` has no spanning `Q₃`. -/
theorem erdos_1035_const_le (c : ℝ)
    (h : ∀ n : ℕ, ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
      (∀ v, (G.degree v : ℝ) > (1 - c) * 2 ^ n) → (SimpleGraph.hypercube n).IsContained G) :
    c ≤ 3 / 8 := by
  by_contra hc
  push Not at hc
  refine G3_not_isContained (h 3 G3 ?_)
  intro v
  rw [G3_degree v]
  norm_num
  linarith

/-- **The exact threshold for `n = 3` is `6`.** Minimum degree `6` on `8` vertices forces a
spanning `Q₃`, while the `5`-regular graph `K₈ - (C₃ ⊔ C₅)` has none. -/
theorem threshold_three :
    (∀ (G : SimpleGraph (Fin (2 ^ 3))) [DecidableRel G.Adj],
      (∀ v, 6 ≤ G.degree v) → (hypercube 3).IsContained G) ∧
    (∃ (G : SimpleGraph (Fin (2 ^ 3))) (_ : DecidableRel G.Adj),
      (∀ v, G.degree v = 5) ∧ ¬ (hypercube 3).IsContained G) := by
  refine ⟨fun G _ hG => hypercube_isContained_of_degree 3 G (fun v => ?_),
    G3, inferInstance, G3_degree, G3_not_isContained⟩
  have h1 := hG v
  norm_num
  omega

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

/-- **Reduction of Erdős 1035 to the labelling property.** If the labelling property holds with
some density `δ > 0` in every dimension `m ≥ m₀`, then the statement of Erdős 1035 holds. -/
theorem erdos_1035_of_labelling (δ : ℝ) (hδ : 0 < δ) (m₀ : ℕ)
    (hlab : ∀ m ≥ m₀, LabellingProperty δ m) :
    ∃ c > 0, ∀ n : ℕ, ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
      (∀ v, (G.degree v : ℝ) > (1 - c) * 2 ^ n) →
        (SimpleGraph.hypercube n).IsContained G := by
  rw [erdos_1035_iff_eventually]
  refine ⟨δ / 2, by positivity, m₀ + 1, ?_⟩
  intro n hn G _ hG
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact hypercube_isContained_of_labelling δ m (hlab m (by omega)) G hG

/-- The conclusion of `erdos_1035_of_labelling` is the Formal Conjectures statement, verbatim.
The hypothesis `hlab` is not proved in this file. -/
example (δ : ℝ) (hδ : 0 < δ) (m₀ : ℕ) (hlab : ∀ m ≥ m₀, LabellingProperty δ m) :
    type_of% @Erdos1035.erdos_1035 :=
  erdos_1035_of_labelling δ hδ m₀ hlab

/- ### The labelling property for densities below `1 / (4 (m + 1))` -/

/-- A bijection that avoids a sparse set of pairs: if every element lies in at most `D` pairs of
`H` on either side and `2 * D ≤ N`, some bijection `π` has `(x, π x) ∉ H` for all `x`. -/
lemma exists_equiv_avoiding {N : ℕ} (H : Finset (Fin N × Fin N)) (D : ℕ)
    (hX : ∀ x, (H.filter (fun p => p.1 = x)).card ≤ D)
    (hY : ∀ y, (H.filter (fun p => p.2 = y)).card ≤ D) (hD : 2 * D ≤ N) :
    ∃ π : Fin N ≃ Fin N, ∀ x, (x, π x) ∉ H := by
  classical
  have hrow : ∀ x, (Finset.univ.filter (fun y => (x, y) ∈ H)).card ≤ D := by
    intro x
    refine le_trans ?_ (hX x)
    apply Finset.card_le_card_of_injOn (fun y => (x, y))
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_filter] at hy ⊢
      exact ⟨hy.2, rfl⟩
    · intro y _ y' _ h
      exact (Prod.mk.inj h).2
  have hcol : ∀ y, (Finset.univ.filter (fun x => (x, y) ∈ H)).card ≤ D := by
    intro y
    refine le_trans ?_ (hY y)
    apply Finset.card_le_card_of_injOn (fun x => (x, y))
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
      exact ⟨hx.2, rfl⟩
    · intro x _ x' _ h
      exact (Prod.mk.inj h).1
  obtain ⟨g, hginj, hg⟩ : ∃ g : Fin N → Fin N, Function.Injective g ∧
      ∀ x, g x ∈ Finset.univ.filter (fun y => (x, y) ∉ H) := by
    rw [← Finset.all_card_le_biUnion_card_iff_exists_injective]
    intro S
    by_cases hS : S.card ≤ N - D
    · rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp
      · have h1 : Finset.univ.filter (fun y => (x, y) ∉ H) ⊆
            S.biUnion (fun x => Finset.univ.filter (fun y => (x, y) ∉ H)) :=
          Finset.subset_biUnion_of_mem
            (fun x => Finset.univ.filter (fun y => (x, y) ∉ H)) hx
        have h2 := Finset.card_le_card h1
        have h3 : Finset.univ.filter (fun y => (x, y) ∉ H) =
            (Finset.univ.filter (fun y => (x, y) ∈ H))ᶜ := by
          ext y; simp
        rw [h3, Finset.card_compl, Fintype.card_fin] at h2
        have h4 := hrow x
        omega
    · have hall : S.biUnion (fun x => Finset.univ.filter (fun y => (x, y) ∉ H)) =
          Finset.univ := by
        ext y
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_contra hcon
        have hsub : S ⊆ Finset.univ.filter (fun x => (x, y) ∈ H) := by
          intro x hx
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hxy
          exact hcon ⟨x, hx, hxy⟩
        have h5 := Finset.card_le_card hsub
        have h6 := hcol y
        omega
      rw [hall, Finset.card_univ, Fintype.card_fin]
      have := Finset.card_le_univ S
      simpa using this
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), fun x => ?_⟩
  have := hg x
  rw [Finset.mem_filter] at this
  exact this.2

/-- **The labelling property in the Sauer–Spencer range.** If `4 (m + 1) δ < 1`, then
`LabellingProperty δ m` holds. So the hypothesis of `erdos_1035_of_labelling` is satisfiable
for small densities; what is open is a density that does not depend on `m`. -/
theorem labellingProperty_of_small (δ : ℝ) (m : ℕ) (h : 4 * ((m : ℝ) + 1) * δ < 1) :
    LabellingProperty δ m := by
  intro H hX hY
  -- integer degree bound
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ, D = ⌊δ * 2 ^ m⌋₊ := ⟨_, rfl⟩
  have hXD : ∀ x, (H.filter (fun p => p.1 = x)).card ≤ D := by
    intro x; rw [hDdef]; exact Nat.le_floor (hX x)
  have hYD : ∀ y, (H.filter (fun p => p.2 = y)).card ≤ D := by
    intro y; rw [hDdef]; exact Nat.le_floor (hY y)
  have hpos : (0 : ℝ) < 2 ^ m := by positivity
  have hδ0 : 0 ≤ δ * 2 ^ m := le_trans (Nat.cast_nonneg _) (hX ⟨0, Nat.pos_of_ne_zero (by positivity)⟩)
  have hDreal : (D : ℝ) ≤ δ * 2 ^ m := by rw [hDdef]; exact Nat.floor_le hδ0
  have hkey : 4 * (m + 1) * D < 2 ^ m := by
    have h1 : (4 * ((m : ℝ) + 1)) * (D : ℝ) ≤ (4 * ((m : ℝ) + 1)) * (δ * 2 ^ m) :=
      mul_le_mul_of_nonneg_left hDreal (by positivity)
    have h2 : (4 * ((m : ℝ) + 1) * δ) * 2 ^ m < 1 * 2 ^ m := mul_lt_mul_of_pos_right h hpos
    have h3 : (4 * ((m : ℝ) + 1)) * (D : ℝ) < 2 ^ m := by nlinarith
    exact_mod_cast h3
  have hD2 : 2 * D ≤ 2 ^ m := by nlinarith [Nat.zero_le (m * D)]
  -- a bijection `π` between the two sides that avoids `H`
  obtain ⟨π, hπ⟩ := exists_equiv_avoiding H D hXD hYD hD2
  -- the conflict graph on the first side
  let Γ : SimpleGraph (Fin (2 ^ m)) :=
    { Adj := fun x x' => x ≠ x' ∧ ((x, π x') ∈ H ∨ (x', π x) ∈ H)
      symm := ⟨fun _ _ hxx => ⟨hxx.1.symm, hxx.2.symm⟩⟩
      loopless := ⟨fun _ hxx => hxx.1 rfl⟩ }
  have : DecidableRel Γ.Adj := fun x x' =>
    inferInstanceAs (Decidable (x ≠ x' ∧ ((x, π x') ∈ H ∨ (x', π x) ∈ H)))
  have hΓ : ∀ x, Γ.degree x ≤ 2 * D := by
    intro x
    have hsub : Γ.neighborFinset x ⊆
        (Finset.univ.filter (fun x' => (x, π x') ∈ H)) ∪
          (Finset.univ.filter (fun x' => (x', π x) ∈ H)) := by
      intro x' hx'
      rw [mem_neighborFinset] at hx'
      obtain ⟨_, hx2⟩ := hx'
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hx2 with hx2 | hx2
      · exact Or.inl ⟨Finset.mem_univ _, hx2⟩
      · exact Or.inr ⟨Finset.mem_univ _, hx2⟩
    have h1 : (Finset.univ.filter (fun x' => (x, π x') ∈ H)).card ≤ D := by
      refine le_trans ?_ (hXD x)
      apply Finset.card_le_card_of_injOn (fun x' => (x, π x'))
      · intro x' hx'
        rw [Finset.mem_coe, Finset.mem_filter] at hx' ⊢
        exact ⟨hx'.2, rfl⟩
      · intro a _ b _ hab
        exact π.injective (Prod.mk.inj hab).2
    have h2 : (Finset.univ.filter (fun x' => (x', π x) ∈ H)).card ≤ D := by
      refine le_trans ?_ (hYD (π x))
      apply Finset.card_le_card_of_injOn (fun x' => (x', π x))
      · intro x' hx'
        rw [Finset.mem_coe, Finset.mem_filter] at hx' ⊢
        exact ⟨hx'.2, rfl⟩
      · intro a _ b _ hab
        exact (Prod.mk.inj hab).1
    have h3 := Finset.card_le_card hsub
    have h4 := Finset.card_union_le (Finset.univ.filter (fun x' => (x, π x') ∈ H))
      (Finset.univ.filter (fun x' => (x', π x) ∈ H))
    have h5 : Γ.degree x = (Γ.neighborFinset x).card := rfl
    omega
  -- pack the cube with the conflict graph
  have hcard : Fintype.card (Fin m → Bool) = Fintype.card (Fin (2 ^ m)) := by simp
  have hN : 2 * m * (2 * D) < Fintype.card (Fin m → Bool) := by
    rw [hcard, Fintype.card_fin]
    nlinarith [Nat.zero_le D]
  obtain ⟨σ, hσ⟩ := exists_packing (hypercube m) Γ (Fintype.equivOfCardEq hcard) m (2 * D)
    (hypercube_degree_le m) hΓ hN
  refine ⟨σ, fun a => π (σ a), σ.injective, π.injective.comp σ.injective, ?_⟩
  intro a a' hd
  by_cases haa : a = a'
  · subst haa
    exact hπ (σ a)
  · have hne : ∃ i, a i ≠ a' i := Function.ne_iff.mp haa
    obtain ⟨i, hi⟩ := hne
    have hpos' : 0 < (Finset.univ.filter (fun i => a i ≠ a' i)).card :=
      Finset.card_pos.mpr ⟨i, by simpa using hi⟩
    have hadj : (hypercube m).Adj a a' := by
      rw [hypercube_adj]
      omega
    have hnot := hσ a a' hadj
    intro hmem
    exact hnot ⟨σ.injective.ne haa, Or.inl hmem⟩

end Erdos1035Attempt

#print axioms Erdos1035Attempt.exists_packing
#print axioms Erdos1035Attempt.erdos_1035_inv_dim
#print axioms Erdos1035Attempt.erdos_1035_bounded
#print axioms Erdos1035Attempt.erdos_1035_iff_eventually
#print axioms Erdos1035Attempt.erdos_1035_eventual_const_le
#print axioms Erdos1035Attempt.erdos_1035_const_le
#print axioms Erdos1035Attempt.threshold_three
#print axioms Erdos1035Attempt.hypercube_isContained_of_labelling
#print axioms Erdos1035Attempt.erdos_1035_of_labelling
#print axioms Erdos1035Attempt.labellingProperty_of_small
