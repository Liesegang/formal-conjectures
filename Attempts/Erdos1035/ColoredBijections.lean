import FormalConjectures.ErdosProblems.«1035»

/-!
# Bijections that respect a colouring: the local lemma and concentration

**This file does not prove Erdős 1035.** It proves ingredients of Steps 5 and 6 of the
human-style proof of Theorem R (`POLYNOMIAL_BOUND.md`). Theorem R as a whole is not formalized.

In `POLYNOMIAL_BOUND.md` the random object is one bijection for every cell. Here these
bijections form one bijection `σ : U ≃ V` that respects colourings `cU : U → C` and `cV : V → C`
(the colour of a place is its cell, the colour of a vertex is its pool). The set of these
bijections is `coloredBij cU cV`, with the uniform distribution.

## Main results

* `card_avoid_ge_of_lopsided` and `exists_avoid_of_lopsided`: the lopsided local lemma with
  weights (Erdős–Spencer), for the uniform distribution on a finite set `S`. Every event `E i`
  has a set `Γ i` of neighbours and a weight `x i`. The events are negatively dependent on the
  events outside their neighbourhood (`hneg`), and `E i` has proportion at most
  `x i * ∏ j ∈ Γ i, (1 - x j)` in `S`. Then at least the proportion `∏ i, (1 - x i)` of `S`
  avoids all events.
* `card_canon_mul_le` and `card_avoid_inter_canon_mul_le`: negative dependency. A set `M` of
  pairs defines the canonical event `canon M` (the bijections that contain all pairs of `M`).
  The event `canon M` is negatively dependent on every family of canonical events that do not
  conflict with `M`. For one colour class this is Theorem 1 of Lu and Székely (Electron. J.
  Combin. 14 (2007), R63); the proof here exchanges two values of a bijection. The induction on
  the number of cells of Lemma N (`NegDep.lean`) is not needed in this setting.
* `exists_coloredBij_avoiding`: the two results together. If every canonical event of a family
  has a weight as in the local lemma, where the neighbours are the conflicting events, then some
  colour-respecting bijection avoids all of them.
* `card_ge_le_of_swap_lipschitz` and `card_le_le_of_swap_lipschitz`: concentration ("Azuma's
  inequality for `f`" in Step 5). If `F` depends only on the values at the places of `D` and
  exchanging two values of the same colour changes `F` by at most `c`, then `F` deviates from
  its mean by `t` in one direction for at most the proportion `exp (-2 t ^ 2 / (|D| c ^ 2))` of
  the bijections. (`POLYNOMIAL_BOUND.md` uses the weaker bound `exp (-t ^ 2 / (2 |D| c ^ 2))`.)
* `card_canon_pairsOn_eq`, `card_filter_evalAt_mul` and `update_mem_validTuples_iff`: the values
  of a colour-respecting bijection at given places `e i` are uniform on the valid tuples (the
  injective tuples with the right colours), and a coordinate of a valid tuple can take exactly
  the values of its colour that the other coordinates do not use. This is the bridge for
  applying Lemma K′ (`KillCounting.lean`) to the values at the places of a closed neighbourhood.
* `exists_coloredBij_avoiding_families` and `exists_coloredBij_avoiding_events`: the local lemma
  in the form used in Step 6. The event `Bad i` depends only on the values at the places of
  `D i` and has a factor `lam i`. For every `σ₀` in the event, `lam i` times the probability of
  agreeing with `σ₀` on `D i` is at most `1 / 2`, and the factors times the probabilities of
  "`Bad j` holds and the values on `D j` conflict with the values of `σ₀` on `D i`" add up to
  at most `τ i`, where `lam i * (1 - τ i) ≥ 1` or `lam i * exp (-2 τ i) ≥ 1`. Then some
  colour-respecting bijection avoids all events.
* `exists_finset_card_inter_lt`: a set of `w₁` elements that meets every set of a finite family
  in fewer than the expected number plus `t` elements (used for Claim 7).
-/

namespace Erdos1035Attempt

open Finset

/- ### The lopsided local lemma -/

section Lopsided

variable {Ω ι : Type*} [DecidableEq Ω] [DecidableEq ι]

/-- The points of `S` that avoid the events with index in `T`. -/
def avoid (S : Finset Ω) (E : ι → Finset Ω) (T : Finset ι) : Finset Ω :=
  S.filter (fun ω => ∀ j ∈ T, ω ∉ E j)

omit [DecidableEq ι] in
theorem mem_avoid {S : Finset Ω} {E : ι → Finset Ω} {T : Finset ι} {ω : Ω} :
    ω ∈ avoid S E T ↔ ω ∈ S ∧ ∀ j ∈ T, ω ∉ E j := by
  rw [avoid, Finset.mem_filter]

omit [DecidableEq ι] in
theorem avoid_empty (S : Finset Ω) (E : ι → Finset Ω) : avoid S E ∅ = S := by
  simp [avoid]

theorem avoid_insert (S : Finset Ω) (E : ι → Finset Ω) (j : ι) (T : Finset ι) :
    avoid S E (insert j T) = avoid S E T \ E j := by
  ext ω
  simp only [avoid, Finset.mem_filter, Finset.mem_insert, Finset.mem_sdiff, forall_eq_or_imp]
  tauto

omit [DecidableEq ι] in
theorem avoid_subset (S : Finset Ω) (E : ι → Finset Ω) {T T' : Finset ι} (h : T ⊆ T') :
    avoid S E T' ⊆ avoid S E T := by
  intro ω hω
  rw [mem_avoid] at hω ⊢
  exact ⟨hω.1, fun j hj => hω.2 j (h hj)⟩

theorem card_avoid_insert (S : Finset Ω) (E : ι → Finset Ω) (j : ι) (T : Finset ι) :
    ((avoid S E (insert j T)).card : ℝ) =
      (avoid S E T).card - (avoid S E T ∩ E j).card := by
  rw [avoid_insert]
  have h : ((avoid S E T \ E j).card : ℝ) + ((avoid S E T ∩ E j).card : ℝ) =
      (avoid S E T).card := by
    exact_mod_cast Finset.card_sdiff_add_card_inter (avoid S E T) (E j)
  linarith

/-- If every event has conditional proportion at most `x i` given that fewer than `n` other
events are avoided, then avoiding the events of `U` as well costs at most the factor
`∏ j ∈ U, (1 - x j)`. -/
theorem card_avoid_union_ge (S : Finset Ω) (E : ι → Finset Ω) (x : ι → ℝ)
    (hx1 : ∀ i, x i ≤ 1) (n : ℕ)
    (hkey : ∀ T' : Finset ι, T'.card < n → ∀ i, i ∉ T' →
      ((avoid S E T' ∩ E i).card : ℝ) ≤ x i * (avoid S E T').card)
    (T₂ U : Finset ι) (hdisj : Disjoint T₂ U) (hcard : (T₂ ∪ U).card ≤ n) :
    (∏ j ∈ U, (1 - x j)) * (avoid S E T₂).card ≤ ((avoid S E (T₂ ∪ U)).card : ℝ) := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert j U' hj ih =>
    rw [Finset.disjoint_insert_right] at hdisj
    have hjT : j ∉ T₂ ∪ U' := by
      rw [Finset.mem_union, not_or]
      exact ⟨hdisj.1, hj⟩
    rw [Finset.union_insert] at hcard ⊢
    rw [Finset.card_insert_of_notMem hjT] at hcard
    have IH := ih hdisj.2 (by omega)
    have hk := hkey (T₂ ∪ U') (by omega) j hjT
    rw [card_avoid_insert, Finset.prod_insert hj]
    have h1 : 0 ≤ 1 - x j := by linarith [hx1 j]
    nlinarith [mul_le_mul_of_nonneg_left IH h1]

/-- **The lopsided local lemma**, counting form. -/
theorem card_avoid_ge_of_lopsided [Fintype ι] (S : Finset Ω) (E : ι → Finset Ω)
    (Γ : ι → Finset ι) (x : ι → ℝ) (hS : S.Nonempty) (hx0 : ∀ i, 0 ≤ x i)
    (hx1 : ∀ i, x i ≤ 1)
    (hneg : ∀ i, ∀ T : Finset ι, i ∉ T → Disjoint T (Γ i) →
      ((avoid S E T ∩ E i).card : ℝ) * S.card ≤ ((S ∩ E i).card : ℝ) * (avoid S E T).card)
    (hp : ∀ i, ((S ∩ E i).card : ℝ) ≤ x i * (∏ j ∈ Γ i, (1 - x j)) * S.card) :
    (∏ i, (1 - x i)) * S.card ≤ ((avoid S E univ).card : ℝ) := by
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have key : ∀ n, ∀ T : Finset ι, T.card < n → ∀ i, i ∉ T →
      ((avoid S E T ∩ E i).card : ℝ) ≤ x i * (avoid S E T).card := by
    intro n
    induction n with
    | zero =>
      intro T hT
      omega
    | succ n ih =>
      intro T hT i hi
      have hTeq : T \ Γ i ∪ T ∩ Γ i = T := Finset.sdiff_union_inter T (Γ i)
      have hiT₂ : i ∉ T \ Γ i := fun h => hi (Finset.sdiff_subset h)
      have hneg' := hneg i (T \ Γ i) hiT₂ Finset.sdiff_disjoint
      have hp' := hp i
      have hchain := card_avoid_union_ge S E x hx1 n ih (T \ Γ i) (T ∩ Γ i)
        (Finset.disjoint_sdiff_inter T (Γ i)) (by rw [hTeq]; omega)
      rw [hTeq] at hchain
      have hprod : ∏ j ∈ Γ i, (1 - x j) ≤ ∏ j ∈ T ∩ Γ i, (1 - x j) := by
        rw [← Finset.prod_sdiff (Finset.inter_subset_right : T ∩ Γ i ⊆ Γ i)]
        have h1 : ∏ j ∈ Γ i \ (T ∩ Γ i), (1 - x j) ≤ 1 :=
          Finset.prod_le_one (fun j _ => by linarith [hx1 j]) (fun j _ => by linarith [hx0 j])
        have h2 : 0 ≤ ∏ j ∈ T ∩ Γ i, (1 - x j) :=
          Finset.prod_nonneg fun j _ => by linarith [hx1 j]
        nlinarith
      have hmono : ((avoid S E T ∩ E i).card : ℝ) ≤ (avoid S E (T \ Γ i) ∩ E i).card := by
        exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter
          (avoid_subset S E Finset.sdiff_subset) (Finset.Subset.refl _))
      have hv₂ : (0 : ℝ) ≤ (avoid S E (T \ Γ i)).card := Nat.cast_nonneg _
      have h1 : ((avoid S E (T \ Γ i) ∩ E i).card : ℝ) * S.card ≤
          x i * (∏ j ∈ Γ i, (1 - x j)) * (avoid S E (T \ Γ i)).card * S.card := by
        have := mul_le_mul_of_nonneg_right hp' hv₂
        nlinarith
      have h2 : ((avoid S E (T \ Γ i) ∩ E i).card : ℝ) ≤
          x i * (∏ j ∈ Γ i, (1 - x j)) * (avoid S E (T \ Γ i)).card :=
        le_of_mul_le_mul_right h1 hSpos
      have h3 : x i * (∏ j ∈ Γ i, (1 - x j)) * (avoid S E (T \ Γ i)).card ≤
          x i * ((∏ j ∈ T ∩ Γ i, (1 - x j)) * (avoid S E (T \ Γ i)).card) := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod hv₂) (hx0 i)
        linarith
      have h4 := mul_le_mul_of_nonneg_left hchain (hx0 i)
      linarith
  have hfin := card_avoid_union_ge S E x hx1 (Fintype.card ι + 1) (key _) ∅ univ
    (Finset.disjoint_empty_left _) (by simp [Finset.card_univ])
  rwa [avoid_empty, Finset.empty_union] at hfin

/-- **The lopsided local lemma**: some point of `S` avoids all events. -/
theorem exists_avoid_of_lopsided [Fintype ι] (S : Finset Ω) (E : ι → Finset Ω)
    (Γ : ι → Finset ι) (x : ι → ℝ) (hS : S.Nonempty) (hx0 : ∀ i, 0 ≤ x i)
    (hx1 : ∀ i, x i < 1)
    (hneg : ∀ i, ∀ T : Finset ι, i ∉ T → Disjoint T (Γ i) →
      ((avoid S E T ∩ E i).card : ℝ) * S.card ≤ ((S ∩ E i).card : ℝ) * (avoid S E T).card)
    (hp : ∀ i, ((S ∩ E i).card : ℝ) ≤ x i * (∏ j ∈ Γ i, (1 - x j)) * S.card) :
    ∃ ω ∈ S, ∀ i, ω ∉ E i := by
  have h := card_avoid_ge_of_lopsided S E Γ x hS hx0 (fun i => (hx1 i).le) hneg hp
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hpos : 0 < (∏ i, (1 - x i)) * S.card :=
    mul_pos (Finset.prod_pos fun i _ => by linarith [hx1 i]) hSpos
  have hcard : 0 < (avoid S E univ).card := by exact_mod_cast lt_of_lt_of_le hpos h
  obtain ⟨ω, hω⟩ := Finset.card_pos.1 hcard
  rw [mem_avoid] at hω
  exact ⟨ω, hω.1, fun i => hω.2 i (Finset.mem_univ i)⟩

end Lopsided

/- ### Negative dependency for bijections that respect a colouring -/

section Bijections

variable {U V C : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  [DecidableEq C]

/-- The bijections that respect the colourings `cU` and `cV`. -/
def coloredBij (cU : U → C) (cV : V → C) : Finset (U ≃ V) :=
  univ.filter (fun σ => ∀ u, cV (σ u) = cU u)

/-- The canonical event of `M`: the bijections that contain all pairs of `M`. -/
def canon (M : Finset (U × V)) : Finset (U ≃ V) :=
  univ.filter (fun σ => ∀ p ∈ M, σ p.1 = p.2)

/-- Change `σ` so that `u` is mapped to `v`, by exchanging the values `σ u` and `v`. -/
def setVal (u : U) (v : V) (σ : U ≃ V) : U ≃ V :=
  σ.trans (Equiv.swap (σ u) v)

theorem mem_coloredBij {cU : U → C} {cV : V → C} {σ : U ≃ V} :
    σ ∈ coloredBij cU cV ↔ ∀ u, cV (σ u) = cU u := by
  simp [coloredBij]

theorem mem_canon {M : Finset (U × V)} {σ : U ≃ V} :
    σ ∈ canon M ↔ ∀ p ∈ M, σ p.1 = p.2 := by
  simp [canon]

omit [Fintype U] [Fintype V] [DecidableEq U] in
theorem setVal_apply_self (u : U) (v : V) (σ : U ≃ V) : setVal u v σ u = v := by
  simp [setVal]

omit [Fintype U] [Fintype V] [DecidableEq U] in
theorem setVal_apply_of_ne (u : U) (v : V) (σ : U ≃ V) {a : U} (hau : a ≠ u)
    (hav : σ a ≠ v) : setVal u v σ a = σ a := by
  simp only [setVal, Equiv.trans_apply]
  exact Equiv.swap_apply_of_ne_of_ne (fun h => hau (σ.injective h)) hav

/-- Exchanging two values of the same colour keeps a bijection colour-respecting. -/
theorem trans_swap_mem_coloredBij {cU : U → C} {cV : V → C} {σ : U ≃ V}
    (hσ : σ ∈ coloredBij cU cV) {w v : V} (hwv : cV w = cV v) :
    σ.trans (Equiv.swap w v) ∈ coloredBij cU cV := by
  rw [mem_coloredBij] at hσ ⊢
  intro a
  rw [Equiv.trans_apply]
  by_cases h1 : σ a = w
  · rw [h1, Equiv.swap_apply_left, ← hwv, ← h1]
    exact hσ a
  · by_cases h2 : σ a = v
    · rw [h2, Equiv.swap_apply_right, hwv, ← h2]
      exact hσ a
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      exact hσ a

theorem setVal_mem_coloredBij {cU : U → C} {cV : V → C} {u : U} {v : V}
    (huv : cV v = cU u) {σ : U ≃ V} (hσ : σ ∈ coloredBij cU cV) :
    setVal u v σ ∈ coloredBij cU cV :=
  trans_swap_mem_coloredBij hσ (by rw [(mem_coloredBij.1 hσ) u, huv])

/-- **Negative dependency, conditional form.** Let `M` be a set of pairs that is a matching
and respects the colours, and let the set `B` be closed under the maps `setVal p.1 p.2` for
`p ∈ M`. Then `B` is at least as likely given the canonical event of `M` as without it. -/
theorem card_canon_mul_le (cU : U → C) (cV : V → C) (B : Finset (U ≃ V))
    (M : Finset (U × V)) (hM : ∀ p ∈ M, ∀ q ∈ M, (p.1 = q.1 ↔ p.2 = q.2))
    (hcol : ∀ p ∈ M, cV p.2 = cU p.1)
    (hB : ∀ p ∈ M, ∀ σ ∈ B, setVal p.1 p.2 σ ∈ B) :
    ((coloredBij cU cV ∩ canon M).card : ℝ) * (coloredBij cU cV ∩ B).card ≤
      ((coloredBij cU cV ∩ canon M ∩ B).card : ℝ) * (coloredBij cU cV).card := by
  induction M using Finset.induction_on with
  | empty =>
    have h : canon (∅ : Finset (U × V)) = univ := by
      ext σ
      simp [mem_canon]
    rw [h, Finset.inter_univ]
    exact le_of_eq (mul_comm _ _)
  | insert p M' hp ih =>
    have IH := ih (fun a ha b hb => hM a (Finset.mem_insert_of_mem ha) b
        (Finset.mem_insert_of_mem hb))
      (fun a ha => hcol a (Finset.mem_insert_of_mem ha))
      (fun a ha => hB a (Finset.mem_insert_of_mem ha))
    have hpM : p ∈ insert p M' := Finset.mem_insert_self p M'
    -- the other pairs use other vertices
    have hne : ∀ q ∈ M', q.1 ≠ p.1 ∧ q.2 ≠ p.2 := by
      intro q hq
      have hiff := hM q (Finset.mem_insert_of_mem hq) p hpM
      constructor
      · intro h1
        exact hp ((Prod.ext h1 (hiff.1 h1) : q = p) ▸ hq)
      · intro h2
        exact hp ((Prod.ext (hiff.2 h2) h2 : q = p) ▸ hq)
    -- the canonical event of `insert p M'`
    have hcanon : ∀ σ : U ≃ V, σ ∈ canon (insert p M') ↔ σ p.1 = p.2 ∧ σ ∈ canon M' := by
      intro σ
      rw [mem_canon, mem_canon, Finset.forall_mem_insert]
    -- the allowed values for `p.1`
    set W : Finset V := univ.filter (fun w => cV w = cU p.1 ∧ ∀ q ∈ M', q.2 ≠ w) with hW
    have hpW : p.2 ∈ W := by
      rw [hW, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hcol p hpM, fun q hq => (hne q hq).2⟩
    have hWpos : (0 : ℝ) < W.card := by exact_mod_cast Finset.card_pos.2 ⟨p.2, hpW⟩
    -- `setVal` maps the old event into the new one
    have hmap : ∀ σ ∈ coloredBij cU cV ∩ canon M',
        setVal p.1 p.2 σ ∈ coloredBij cU cV ∩ canon (insert p M') := by
      intro σ hσ
      rw [Finset.mem_inter] at hσ ⊢
      refine ⟨setVal_mem_coloredBij (hcol p hpM) hσ.1, ?_⟩
      rw [hcanon]
      refine ⟨setVal_apply_self _ _ _, ?_⟩
      rw [mem_canon]
      intro q hq
      have hq' := (mem_canon.1 hσ.2) q hq
      rw [setVal_apply_of_ne _ _ _ (hne q hq).1 (by rw [hq']; exact (hne q hq).2)]
      exact hq'
    -- every fibre has `|W|` elements
    have hfib : ∀ τ ∈ coloredBij cU cV ∩ canon (insert p M'),
        ((coloredBij cU cV ∩ canon M').filter (fun σ => setVal p.1 p.2 σ = τ)).card =
          W.card := by
      intro τ hτ
      rw [Finset.mem_inter, hcanon] at hτ
      obtain ⟨hτS, hτp, hτM⟩ := hτ
      refine Finset.card_bij' (fun σ _ => σ p.1) (fun w _ => τ.trans (Equiv.swap w p.2))
        ?_ ?_ ?_ ?_
      · -- the value at `p.1` is allowed
        intro σ hσ
        rw [Finset.mem_filter, Finset.mem_inter] at hσ
        show σ p.1 ∈ W
        rw [hW, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, (mem_coloredBij.1 hσ.1.1) p.1, fun q hq h => ?_⟩
        have hq' := (mem_canon.1 hσ.1.2) q hq
        exact (hne q hq).1 (σ.injective (hq'.trans h))
      · -- an allowed value gives a point of the fibre
        intro w hw
        rw [hW, Finset.mem_filter] at hw
        show τ.trans (Equiv.swap w p.2) ∈
          (coloredBij cU cV ∩ canon M').filter (fun σ => setVal p.1 p.2 σ = τ)
        rw [Finset.mem_filter, Finset.mem_inter]
        refine ⟨⟨trans_swap_mem_coloredBij hτS (by rw [hw.2.1, hcol p hpM]), ?_⟩, ?_⟩
        · rw [mem_canon]
          intro q hq
          have hq' := (mem_canon.1 hτM) q hq
          rw [Equiv.trans_apply, hq']
          exact Equiv.swap_apply_of_ne_of_ne (hw.2.2 q hq) (hne q hq).2
        · have h1 : (τ.trans (Equiv.swap w p.2)) p.1 = w := by
            rw [Equiv.trans_apply, hτp, Equiv.swap_apply_right]
          rw [setVal, h1, Equiv.trans_assoc, Equiv.swap_swap, Equiv.trans_refl]
      · -- left inverse
        intro σ hσ
        rw [Finset.mem_filter] at hσ
        show τ.trans (Equiv.swap (σ p.1) p.2) = σ
        rw [← hσ.2, setVal, Equiv.trans_assoc, Equiv.swap_swap, Equiv.trans_refl]
      · -- right inverse
        intro w _
        show (τ.trans (Equiv.swap w p.2)) p.1 = w
        rw [Equiv.trans_apply, hτp, Equiv.swap_apply_right]
    -- count the old event through the fibres
    have hcard1 : ((coloredBij cU cV ∩ canon M').card : ℝ) =
        (coloredBij cU cV ∩ canon (insert p M')).card * W.card := by
      have h := Finset.card_eq_sum_card_fiberwise hmap
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at h
      exact_mod_cast h
    have hcard2 : ((coloredBij cU cV ∩ canon M' ∩ B).card : ℝ) ≤
        (coloredBij cU cV ∩ canon (insert p M') ∩ B).card * W.card := by
      have hmap' : ∀ σ ∈ coloredBij cU cV ∩ canon M' ∩ B,
          setVal p.1 p.2 σ ∈ coloredBij cU cV ∩ canon (insert p M') ∩ B := by
        intro σ hσ
        rw [Finset.mem_inter] at hσ ⊢
        exact ⟨hmap σ hσ.1, hB p hpM σ hσ.2⟩
      have h := Finset.card_eq_sum_card_fiberwise hmap'
      have hle : ∀ τ ∈ coloredBij cU cV ∩ canon (insert p M') ∩ B,
          ((coloredBij cU cV ∩ canon M' ∩ B).filter
            (fun σ => setVal p.1 p.2 σ = τ)).card ≤ W.card := by
        intro τ hτ
        rw [← hfib τ (Finset.mem_inter.1 hτ).1]
        exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_left)
      have h2 := Finset.sum_le_sum hle
      rw [← h, Finset.sum_const, smul_eq_mul] at h2
      exact_mod_cast h2
    have hS0 : (0 : ℝ) ≤ (coloredBij cU cV).card := Nat.cast_nonneg _
    have h3 : ((coloredBij cU cV ∩ canon (insert p M')).card : ℝ) *
        (coloredBij cU cV ∩ B).card * W.card ≤
        ((coloredBij cU cV ∩ canon (insert p M') ∩ B).card : ℝ) *
          (coloredBij cU cV).card * W.card := by
      have h4 := mul_le_mul_of_nonneg_right hcard2 hS0
      rw [hcard1] at IH
      nlinarith
    exact le_of_mul_le_mul_right h3 hWpos

/-- **Negative dependency.** The canonical event of `M` is negatively dependent on every family
of canonical events `canon (N j)`, `j ∈ T`, that do not conflict with `M`. -/
theorem card_avoid_inter_canon_mul_le {ι : Type*} [DecidableEq ι] (cU : U → C) (cV : V → C)
    (N : ι → Finset (U × V)) (M : Finset (U × V)) (T : Finset ι)
    (hM : ∀ p ∈ M, ∀ q ∈ M, (p.1 = q.1 ↔ p.2 = q.2))
    (hcol : ∀ p ∈ M, cV p.2 = cU p.1)
    (hnc : ∀ j ∈ T, ∀ p ∈ M, ∀ q ∈ N j, (q.1 = p.1 ↔ q.2 = p.2)) :
    ((avoid (coloredBij cU cV) (fun j => canon (N j)) T ∩ canon M).card : ℝ) *
        (coloredBij cU cV).card ≤
      ((coloredBij cU cV ∩ canon M).card : ℝ) *
        (avoid (coloredBij cU cV) (fun j => canon (N j)) T).card := by
  classical
  -- the union of the canonical events
  set B : Finset (U ≃ V) := univ.filter (fun σ => ∃ j ∈ T, σ ∈ canon (N j)) with hBdef
  have hB : ∀ p ∈ M, ∀ σ ∈ B, setVal p.1 p.2 σ ∈ B := by
    intro p hp σ hσ
    rw [hBdef, Finset.mem_filter] at hσ ⊢
    obtain ⟨j, hj, hσj⟩ := hσ.2
    refine ⟨Finset.mem_univ _, j, hj, ?_⟩
    rw [mem_canon] at hσj ⊢
    intro q hq
    have hiff := hnc j hj p hp q hq
    by_cases h1 : q.1 = p.1
    · rw [h1, setVal_apply_self]
      exact (hiff.1 h1).symm
    · have h2 : σ q.1 ≠ p.2 := by
        rw [hσj q hq]
        exact fun h => h1 (hiff.2 h)
      rw [setVal_apply_of_ne _ _ _ h1 h2]
      exact hσj q hq
  have hmain := card_canon_mul_le cU cV B M hM hcol hB
  -- avoiding the events is the complement of `B`
  have hav : avoid (coloredBij cU cV) (fun j => canon (N j)) T = coloredBij cU cV \ B := by
    ext σ
    simp only [avoid, Finset.mem_filter, Finset.mem_sdiff, hBdef, Finset.mem_univ, true_and,
      not_exists, not_and]
  have h1 : ((coloredBij cU cV \ B).card : ℝ) + ((coloredBij cU cV ∩ B).card : ℝ) =
      (coloredBij cU cV).card := by
    exact_mod_cast Finset.card_sdiff_add_card_inter (coloredBij cU cV) B
  have h2 : (((coloredBij cU cV \ B) ∩ canon M).card : ℝ) +
      ((coloredBij cU cV ∩ canon M ∩ B).card : ℝ) = (coloredBij cU cV ∩ canon M).card := by
    have h3 := Finset.card_sdiff_add_card_inter (coloredBij cU cV ∩ canon M) B
    have h4 : (coloredBij cU cV ∩ canon M) \ B = (coloredBij cU cV \ B) ∩ canon M := by
      ext σ
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [h4] at h3
    exact_mod_cast h3
  rw [hav]
  nlinarith

/-- **The local lemma for canonical events.** Let `N i` be matchings that respect the colours.
If the canonical event of every `N i` has proportion at most `x i * ∏ (1 - x j)`, the product
over the indices `j` whose matching conflicts with `N i`, then some colour-respecting bijection
contains none of the matchings `N i` completely. -/
theorem exists_coloredBij_avoiding {ι : Type*} [Fintype ι] [DecidableEq ι] (cU : U → C)
    (cV : V → C) (hne : (coloredBij cU cV).Nonempty) (N : ι → Finset (U × V)) (x : ι → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1)
    (hM : ∀ i, ∀ p ∈ N i, ∀ q ∈ N i, (p.1 = q.1 ↔ p.2 = q.2))
    (hcol : ∀ i, ∀ p ∈ N i, cV p.2 = cU p.1)
    (Γ : ι → Finset ι)
    (hΓ : ∀ i j, j ∉ Γ i → ∀ p ∈ N i, ∀ q ∈ N j, (q.1 = p.1 ↔ q.2 = p.2))
    (hp : ∀ i, ((coloredBij cU cV ∩ canon (N i)).card : ℝ) ≤
      x i * (∏ j ∈ Γ i, (1 - x j)) * (coloredBij cU cV).card) :
    ∃ σ ∈ coloredBij cU cV, ∀ i, σ ∉ canon (N i) := by
  refine exists_avoid_of_lopsided (coloredBij cU cV) (fun i => canon (N i)) Γ x hne hx0 hx1
    (fun i T _ hT => ?_) hp
  exact card_avoid_inter_canon_mul_le cU cV N (N i) T (hM i) (hcol i)
    (fun j hj => hΓ i j (fun hjΓ => (Finset.disjoint_left.1 hT) hj hjΓ))

end Bijections

/- ### Hoeffding's lemma on a finite set -/

/-- The average of a real function on a finite type. -/
noncomputable def avg {Ω : Type*} [Fintype Ω] (G : Ω → ℝ) : ℝ :=
  (∑ ω, G ω) / Fintype.card Ω

/-- **Hoeffding's lemma** for the uniform measure on a finite type: if the values of `h` lie in
an interval of length `c`, then the average of `exp (lam * (h - avg h))` is at most
`exp (lam ^ 2 * c ^ 2 / 8)`. -/
theorem hoeffding_finite {Ω : Type*} [Fintype Ω] [Nonempty Ω] (h : Ω → ℝ) (c : ℝ)
    (hc : ∀ ω ω', h ω - h ω' ≤ c) (lam : ℝ) :
    avg (fun ω => Real.exp (lam * (h ω - avg h))) ≤ Real.exp (lam ^ 2 * c ^ 2 / 8) := by
  classical
  let _ : MeasurableSpace Ω := ⊤
  have : MeasurableSingletonClass Ω := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : MeasureTheory.Measure Ω, μ = (PMF.uniformOfFintype Ω).toMeasure :=
    ⟨_, rfl⟩
  have : MeasureTheory.IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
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

/-- The average of `F` on the finite set `s`. -/
noncomputable def favg {α : Type*} (s : Finset α) (F : α → ℝ) : ℝ :=
  (∑ x ∈ s, F x) / s.card

/-- **Hoeffding's lemma** on a non-empty finite set. -/
theorem hoeffding_finset {α : Type*} (W : Finset α) (hW : W.Nonempty) (h : α → ℝ) (c : ℝ)
    (hc : ∀ w ∈ W, ∀ w' ∈ W, h w - h w' ≤ c) (lam : ℝ) :
    ∑ w ∈ W, Real.exp (lam * (h w - favg W h)) ≤ W.card * Real.exp (lam ^ 2 * c ^ 2 / 8) := by
  have : Nonempty W := ⟨⟨hW.choose, hW.choose_spec⟩⟩
  have h1 := hoeffding_finite (fun w : W => h w) c (fun w w' => hc w w.2 w' w'.2) lam
  have havg : avg (fun w : W => h w) = favg W h := by
    rw [avg, favg, Finset.sum_coe_sort W h, Fintype.card_coe]
  rw [havg, avg, Finset.sum_coe_sort W (fun w => Real.exp (lam * (h w - favg W h))),
    Fintype.card_coe] at h1
  have hpos : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
  rw [div_le_iff₀ hpos] at h1
  linarith

/- ### Concentration for bijections that respect a colouring -/

section Concentration

variable {U V C : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  [DecidableEq C]

theorem mem_canon_insert {M : Finset (U × V)} {u : U} {w : V} {σ : U ≃ V} :
    σ ∈ canon (insert (u, w) M) ↔ σ u = w ∧ σ ∈ canon M := by
  rw [mem_canon, mem_canon, Finset.forall_mem_insert]

/-- Exchanging the values `w` and `w'` maps the bijections with `σ u = w` to the bijections
with `σ u = w'`. -/
theorem trans_swap_mem_canon_insert (cU : U → C) (cV : V → C) {M : Finset (U × V)} {u : U}
    {w w' : V} (hcw : cV w = cV w') (huM : ∀ p ∈ M, p.1 ≠ u) (hw' : ∀ q ∈ M, q.2 ≠ w')
    {σ : U ≃ V} (hσ : σ ∈ coloredBij cU cV ∩ canon (insert (u, w) M)) :
    σ.trans (Equiv.swap w w') ∈ coloredBij cU cV ∩ canon (insert (u, w') M) := by
  rw [Finset.mem_inter, mem_canon_insert] at hσ ⊢
  obtain ⟨hσS, hσu, hσM⟩ := hσ
  refine ⟨trans_swap_mem_coloredBij hσS hcw, ?_, ?_⟩
  · rw [Equiv.trans_apply, hσu, Equiv.swap_apply_left]
  · rw [mem_canon]
    intro q hq
    have hq' := (mem_canon.1 hσM) q hq
    rw [Equiv.trans_apply, hq']
    refine Equiv.swap_apply_of_ne_of_ne (fun h => ?_) (hw' q hq)
    exact huM q hq (σ.injective (hq'.trans (h.trans hσu.symm)))

omit [Fintype U] [Fintype V] [DecidableEq U] in
theorem trans_swap_trans_swap (σ : U ≃ V) (w w' : V) :
    (σ.trans (Equiv.swap w w')).trans (Equiv.swap w' w) = σ := by
  rw [Equiv.trans_assoc, Equiv.swap_comm w' w, Equiv.swap_swap, Equiv.trans_refl]

/-- The moment generating function of a function of a colour-respecting bijection, given the
pairs of `M`. The function `F` depends only on the values at the places of `D`, and exchanging
two values of the same colour changes it by at most `c`. The set `R` holds the places of `D`
whose values are not yet fixed by `M`. -/
theorem sum_exp_le_of_swap_lipschitz (cU : U → C) (cV : V → C) (F : (U ≃ V) → ℝ)
    (D : Finset U) (c lam : ℝ)
    (hdep : ∀ σ σ' : U ≃ V, (∀ u ∈ D, σ u = σ' u) → F σ = F σ')
    (hlip : ∀ σ ∈ coloredBij cU cV, ∀ v w, cV v = cV w →
      F (σ.trans (Equiv.swap v w)) - F σ ≤ c) (k : ℕ) :
    ∀ (M : Finset (U × V)) (R : Finset U), R.card = k →
      (∀ p ∈ M, ∀ q ∈ M, (p.1 = q.1 ↔ p.2 = q.2)) → (∀ p ∈ M, cV p.2 = cU p.1) →
      (∀ u ∈ R, ∀ p ∈ M, p.1 ≠ u) → (∀ u ∈ D, u ∈ R ∨ ∃ p ∈ M, p.1 = u) →
      ∑ σ ∈ coloredBij cU cV ∩ canon M,
          Real.exp (lam * (F σ - favg (coloredBij cU cV ∩ canon M) F)) ≤
        Real.exp (lam ^ 2 * c ^ 2 * k / 8) * (coloredBij cU cV ∩ canon M).card := by
  induction k with
  | zero =>
    intro M R hR _ _ _ hD
    have hR0 : R = ∅ := Finset.card_eq_zero.1 hR
    have hconst : ∀ σ ∈ coloredBij cU cV ∩ canon M, ∀ σ' ∈ coloredBij cU cV ∩ canon M,
        F σ = F σ' := by
      intro σ hσ σ' hσ'
      refine hdep σ σ' fun u hu => ?_
      rcases hD u hu with h | ⟨p, hp, rfl⟩
      · rw [hR0] at h
        exact absurd h (Finset.notMem_empty u)
      · rw [(mem_canon.1 (Finset.mem_inter.1 hσ).2) p hp,
          (mem_canon.1 (Finset.mem_inter.1 hσ').2) p hp]
    have hterm : ∀ σ ∈ coloredBij cU cV ∩ canon M,
        Real.exp (lam * (F σ - favg (coloredBij cU cV ∩ canon M) F)) = 1 := by
      intro σ hσ
      have hfavg : favg (coloredBij cU cV ∩ canon M) F = F σ := by
        have hpos : (0 : ℝ) < (coloredBij cU cV ∩ canon M).card := by
          exact_mod_cast Finset.card_pos.2 ⟨σ, hσ⟩
        have hne := hpos.ne'
        rw [favg, Finset.sum_congr rfl (fun σ' hσ' => hconst σ' hσ' σ hσ), Finset.sum_const,
          nsmul_eq_mul]
        field_simp
      rw [hfavg, sub_self, mul_zero, Real.exp_zero]
    rw [Finset.sum_congr rfl hterm]
    simp
  | succ k ih =>
    intro M R hR hM hcol hRM hD
    by_cases hempty : coloredBij cU cV ∩ canon M = ∅
    · rw [hempty]
      simp
    obtain ⟨σ₀, hσ₀⟩ := Finset.nonempty_iff_ne_empty.2 hempty
    obtain ⟨u, hu⟩ : R.Nonempty := Finset.card_pos.1 (by omega)
    have huM : ∀ p ∈ M, p.1 ≠ u := hRM u hu
    -- the values that `u` can take
    have hWmem : ∀ w : V, w ∈ univ.filter (fun w => cV w = cU u ∧ ∀ q ∈ M, q.2 ≠ w) ↔
        cV w = cU u ∧ ∀ q ∈ M, q.2 ≠ w := fun w => by simp
    generalize hW : univ.filter (fun w : V => cV w = cU u ∧ ∀ q ∈ M, q.2 ≠ w) = W at hWmem
    -- the refined matchings
    have hMw : ∀ w ∈ W, (∀ p ∈ insert (u, w) M, ∀ q ∈ insert (u, w) M,
        (p.1 = q.1 ↔ p.2 = q.2)) ∧ (∀ p ∈ insert (u, w) M, cV p.2 = cU p.1) := by
      intro w hw
      rw [hWmem] at hw
      constructor
      · intro p hp q hq
        rcases Finset.mem_insert.1 hp with rfl | hp'
        · rcases Finset.mem_insert.1 hq with rfl | hq'
          · exact ⟨fun _ => rfl, fun _ => rfl⟩
          · exact ⟨fun h => absurd h.symm (huM q hq'), fun h => absurd h.symm (hw.2 q hq')⟩
        · rcases Finset.mem_insert.1 hq with rfl | hq'
          · exact ⟨fun h => absurd h (huM p hp'), fun h => absurd h (hw.2 p hp')⟩
          · exact hM p hp' q hq'
      · intro p hp
        rcases Finset.mem_insert.1 hp with rfl | hp'
        · exact hw.1
        · exact hcol p hp'
    have hIH : ∀ w ∈ W, ∑ σ ∈ coloredBij cU cV ∩ canon (insert (u, w) M),
        Real.exp (lam * (F σ - favg (coloredBij cU cV ∩ canon (insert (u, w) M)) F)) ≤
        Real.exp (lam ^ 2 * c ^ 2 * k / 8) *
          (coloredBij cU cV ∩ canon (insert (u, w) M)).card := by
      intro w hw
      refine ih (insert (u, w) M) (R.erase u)
        (by rw [Finset.card_erase_of_mem hu, hR, Nat.add_sub_cancel])
        (hMw w hw).1 (hMw w hw).2 ?_ ?_
      · intro a ha p hp
        rcases Finset.mem_insert.1 hp with rfl | hp'
        · exact (Finset.ne_of_mem_erase ha).symm
        · exact hRM a (Finset.mem_of_mem_erase ha) p hp'
      · intro a ha
        rcases hD a ha with h | ⟨p, hp, hpa⟩
        · by_cases hau : a = u
          · exact Or.inr ⟨(u, w), Finset.mem_insert_self _ _, hau.symm⟩
          · exact Or.inl (Finset.mem_erase.2 ⟨hau, h⟩)
        · exact Or.inr ⟨p, Finset.mem_insert_of_mem hp, hpa⟩
    -- the event splits according to the value at `u`
    have hval : ∀ σ ∈ coloredBij cU cV ∩ canon M, σ u ∈ W ∧
        σ ∈ coloredBij cU cV ∩ canon (insert (u, σ u) M) := by
      intro σ hσ
      rw [Finset.mem_inter] at hσ
      refine ⟨(hWmem _).2 ⟨(mem_coloredBij.1 hσ.1) u, fun q hq h => ?_⟩, ?_⟩
      · exact huM q hq (σ.injective (((mem_canon.1 hσ.2) q hq).trans h))
      · rw [Finset.mem_inter, mem_canon_insert]
        exact ⟨hσ.1, rfl, hσ.2⟩
    have hunion : coloredBij cU cV ∩ canon M =
        W.biUnion (fun w => coloredBij cU cV ∩ canon (insert (u, w) M)) := by
      ext σ
      rw [Finset.mem_biUnion]
      constructor
      · intro hσ
        exact ⟨σ u, (hval σ hσ).1, (hval σ hσ).2⟩
      · rintro ⟨w, _, hσ⟩
        rw [Finset.mem_inter, mem_canon_insert] at hσ
        exact Finset.mem_inter.2 ⟨hσ.1, hσ.2.2⟩
    have hdisj : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' →
        Disjoint (coloredBij cU cV ∩ canon (insert (u, w) M))
          (coloredBij cU cV ∩ canon (insert (u, w') M)) := by
      intro w _ w' _ hne
      rw [Finset.disjoint_left]
      intro σ hσ hσ'
      rw [Finset.mem_inter, mem_canon_insert] at hσ hσ'
      exact hne (hσ.2.1.symm.trans hσ'.2.1)
    -- exchanging two values
    have hswap : ∀ w ∈ W, ∀ w' ∈ W, ∀ σ ∈ coloredBij cU cV ∩ canon (insert (u, w) M),
        σ.trans (Equiv.swap w w') ∈ coloredBij cU cV ∩ canon (insert (u, w') M) := by
      intro w hw w' hw' σ hσ
      rw [hWmem] at hw hw'
      exact trans_swap_mem_canon_insert cU cV (hw.1.trans hw'.1.symm) huM hw'.2 hσ
    have hcardeq : ∀ w ∈ W, ∀ w' ∈ W,
        (coloredBij cU cV ∩ canon (insert (u, w) M)).card =
          (coloredBij cU cV ∩ canon (insert (u, w') M)).card := by
      intro w hw w' hw'
      exact Finset.card_bij' (fun σ _ => σ.trans (Equiv.swap w w'))
        (fun σ _ => σ.trans (Equiv.swap w' w)) (hswap w hw w' hw') (hswap w' hw' w hw)
        (fun σ _ => trans_swap_trans_swap σ w w') (fun σ _ => trans_swap_trans_swap σ w' w)
    -- the common size of the pieces
    obtain ⟨hw₀, hσ₀'⟩ := hval σ₀ hσ₀
    have hNpos : (0 : ℝ) < (coloredBij cU cV ∩ canon (insert (u, σ₀ u) M)).card := by
      exact_mod_cast Finset.card_pos.2 ⟨σ₀, hσ₀'⟩
    generalize hNdef : (coloredBij cU cV ∩ canon (insert (u, σ₀ u) M)).card = N at hNpos
    have hN : ∀ w ∈ W, (coloredBij cU cV ∩ canon (insert (u, w) M)).card = N :=
      fun w hw => (hcardeq w hw (σ₀ u) hw₀).trans hNdef
    have hNne := hNpos.ne'
    have hWne : W.Nonempty := ⟨σ₀ u, hw₀⟩
    have hWpos : (0 : ℝ) < W.card := by exact_mod_cast hWne.card_pos
    have hWne' := hWpos.ne'
    -- the conditional means differ by at most `c`
    have hsumF : ∀ w ∈ W, ∑ σ ∈ coloredBij cU cV ∩ canon (insert (u, w) M), F σ =
        N * favg (coloredBij cU cV ∩ canon (insert (u, w) M)) F := by
      intro w hw
      rw [favg, hN w hw]
      field_simp
    have hmean : ∀ w ∈ W, ∀ w' ∈ W,
        favg (coloredBij cU cV ∩ canon (insert (u, w) M)) F -
          favg (coloredBij cU cV ∩ canon (insert (u, w') M)) F ≤ c := by
      intro w hw w' hw'
      have h1 : ∑ σ ∈ coloredBij cU cV ∩ canon (insert (u, w) M), F σ =
          ∑ σ ∈ coloredBij cU cV ∩ canon (insert (u, w') M),
            F (σ.trans (Equiv.swap w' w)) := by
        refine Finset.sum_bij' (fun σ _ => σ.trans (Equiv.swap w w'))
          (fun σ _ => σ.trans (Equiv.swap w' w)) (hswap w hw w' hw') (hswap w' hw' w hw)
          (fun σ _ => trans_swap_trans_swap σ w w') (fun σ _ => trans_swap_trans_swap σ w' w)
          (fun σ _ => by rw [trans_swap_trans_swap])
      have h2 : ∑ σ ∈ coloredBij cU cV ∩ canon (insert (u, w') M),
          F (σ.trans (Equiv.swap w' w)) ≤
          ∑ σ ∈ coloredBij cU cV ∩ canon (insert (u, w') M), (F σ + c) := by
        refine Finset.sum_le_sum fun σ hσ => ?_
        have hw1 := (hWmem w).1 hw
        have hw2 := (hWmem w').1 hw'
        have := hlip σ (Finset.mem_inter.1 hσ).1 w' w (hw2.1.trans hw1.1.symm)
        linarith
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hN w' hw'] at h2
      have h3 := hsumF w hw
      have h4 := hsumF w' hw'
      have h5 : (N : ℝ) * (favg (coloredBij cU cV ∩ canon (insert (u, w) M)) F -
          favg (coloredBij cU cV ∩ canon (insert (u, w') M)) F) ≤ N * c := by
        linarith
      exact le_of_mul_le_mul_left h5 hNpos
    -- the mean of the event is the mean of the conditional means
    have hcardS : ((coloredBij cU cV ∩ canon M).card : ℝ) = W.card * N := by
      rw [hunion, Finset.card_biUnion hdisj, Finset.sum_congr rfl hN, Finset.sum_const,
        smul_eq_mul]
      push_cast
      ring
    have hsumsplit : ∀ g : (U ≃ V) → ℝ, ∑ σ ∈ coloredBij cU cV ∩ canon M, g σ =
        ∑ w ∈ W, ∑ σ ∈ coloredBij cU cV ∩ canon (insert (u, w) M), g σ := by
      intro g
      rw [hunion]
      exact Finset.sum_biUnion hdisj
    have hm : favg (coloredBij cU cV ∩ canon M) F =
        favg W (fun w => favg (coloredBij cU cV ∩ canon (insert (u, w) M)) F) := by
      have h1 := hsumsplit F
      rw [favg, h1, Finset.sum_congr rfl hsumF, hcardS, ← Finset.mul_sum, favg]
      field_simp
    have hhoeff := hoeffding_finset W hWne
      (fun w => favg (coloredBij cU cV ∩ canon (insert (u, w) M)) F) c hmean lam
    rw [hsumsplit (fun σ => Real.exp (lam * (F σ - favg (coloredBij cU cV ∩ canon M) F))), hm]
    calc ∑ w ∈ W, ∑ σ ∈ coloredBij cU cV ∩ canon (insert (u, w) M),
          Real.exp (lam * (F σ -
            favg W (fun w => favg (coloredBij cU cV ∩ canon (insert (u, w) M)) F)))
        = ∑ w ∈ W, Real.exp (lam * (favg (coloredBij cU cV ∩ canon (insert (u, w) M)) F -
            favg W (fun w => favg (coloredBij cU cV ∩ canon (insert (u, w) M)) F))) *
            ∑ σ ∈ coloredBij cU cV ∩ canon (insert (u, w) M),
              Real.exp (lam * (F σ -
                favg (coloredBij cU cV ∩ canon (insert (u, w) M)) F)) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ ∑ w ∈ W, Real.exp (lam * (favg (coloredBij cU cV ∩ canon (insert (u, w) M)) F -
            favg W (fun w => favg (coloredBij cU cV ∩ canon (insert (u, w) M)) F))) *
            (Real.exp (lam ^ 2 * c ^ 2 * k / 8) * N) := by
          refine Finset.sum_le_sum fun w hw =>
            mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have h5 := hIH w hw
          rwa [hN w hw] at h5
      _ = Real.exp (lam ^ 2 * c ^ 2 * k / 8) * N *
            ∑ w ∈ W, Real.exp (lam * (favg (coloredBij cU cV ∩ canon (insert (u, w) M)) F -
              favg W (fun w => favg (coloredBij cU cV ∩ canon (insert (u, w) M)) F))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          ring
      _ ≤ Real.exp (lam ^ 2 * c ^ 2 * k / 8) * N *
            (W.card * Real.exp (lam ^ 2 * c ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_left hhoeff (by positivity)
      _ = Real.exp (lam ^ 2 * c ^ 2 * ((k + 1 : ℕ) : ℝ) / 8) *
            (coloredBij cU cV ∩ canon M).card := by
          rw [hcardS]
          push_cast
          rw [show lam ^ 2 * c ^ 2 * ((k : ℝ) + 1) / 8 =
            lam ^ 2 * c ^ 2 * k / 8 + lam ^ 2 * c ^ 2 / 8 by ring, Real.exp_add]
          ring

/-- **Concentration, upper tail.** Let `F` depend only on the values of a bijection at the
places of `D`, and let exchanging two values of the same colour change `F` by at most `c`. Then
`F` exceeds its mean by `t` for at most the proportion `exp (-2 t ^ 2 / (|D| c ^ 2))` of the
colour-respecting bijections. -/
theorem card_ge_le_of_swap_lipschitz (cU : U → C) (cV : V → C) (F : (U ≃ V) → ℝ)
    (D : Finset U) (c t : ℝ)
    (hdep : ∀ σ σ' : U ≃ V, (∀ u ∈ D, σ u = σ' u) → F σ = F σ')
    (hlip : ∀ σ ∈ coloredBij cU cV, ∀ v w, cV v = cV w →
      F (σ.trans (Equiv.swap v w)) - F σ ≤ c)
    (ht : 0 ≤ t) (hpos : 0 < (D.card : ℝ) * c ^ 2) :
    (((coloredBij cU cV).filter
        (fun σ => favg (coloredBij cU cV) F + t ≤ F σ)).card : ℝ) ≤
      Real.exp (-2 * t ^ 2 / (D.card * c ^ 2)) * (coloredBij cU cV).card := by
  have hcanon : coloredBij cU cV ∩ canon (∅ : Finset (U × V)) = coloredBij cU cV := by
    ext σ
    simp [mem_canon]
  have hlam : 0 ≤ 4 * t / (D.card * c ^ 2) := by positivity
  generalize hlamdef : 4 * t / ((D.card : ℝ) * c ^ 2) = lam at hlam
  have hmgf := sum_exp_le_of_swap_lipschitz cU cV F D c lam hdep hlip D.card ∅ D rfl
    (by simp) (by simp) (by simp) (fun u hu => Or.inl hu)
  rw [hcanon] at hmgf
  have hmarkov : (((coloredBij cU cV).filter
      (fun σ => favg (coloredBij cU cV) F + t ≤ F σ)).card : ℝ) * Real.exp (lam * t) ≤
      ∑ σ ∈ coloredBij cU cV, Real.exp (lam * (F σ - favg (coloredBij cU cV) F)) := by
    calc (((coloredBij cU cV).filter
          (fun σ => favg (coloredBij cU cV) F + t ≤ F σ)).card : ℝ) * Real.exp (lam * t)
        = ∑ _σ ∈ (coloredBij cU cV).filter
            (fun σ => favg (coloredBij cU cV) F + t ≤ F σ), Real.exp (lam * t) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ (coloredBij cU cV).filter
            (fun σ => favg (coloredBij cU cV) F + t ≤ F σ),
            Real.exp (lam * (F σ - favg (coloredBij cU cV) F)) := by
          refine Finset.sum_le_sum fun σ hσ => Real.exp_le_exp.2 ?_
          exact mul_le_mul_of_nonneg_left (by linarith [(Finset.mem_filter.1 hσ).2]) hlam
      _ ≤ ∑ σ ∈ coloredBij cU cV, Real.exp (lam * (F σ - favg (coloredBij cU cV) F)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => (Real.exp_pos _).le
  have hexp : Real.exp (lam ^ 2 * c ^ 2 * D.card / 8) =
      Real.exp (-2 * t ^ 2 / (D.card * c ^ 2)) * Real.exp (lam * t) := by
    rw [← Real.exp_add]
    congr 1
    rw [← hlamdef]
    have := hpos.ne'
    field_simp
    ring
  rw [hexp] at hmgf
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos (lam * t))
  calc (((coloredBij cU cV).filter
        (fun σ => favg (coloredBij cU cV) F + t ≤ F σ)).card : ℝ) * Real.exp (lam * t)
      ≤ Real.exp (-2 * t ^ 2 / (D.card * c ^ 2)) * Real.exp (lam * t) *
          (coloredBij cU cV).card := hmarkov.trans hmgf
    _ = Real.exp (-2 * t ^ 2 / (D.card * c ^ 2)) * (coloredBij cU cV).card *
          Real.exp (lam * t) := by ring

/-- **Concentration, lower tail.** -/
theorem card_le_le_of_swap_lipschitz (cU : U → C) (cV : V → C) (F : (U ≃ V) → ℝ)
    (D : Finset U) (c t : ℝ)
    (hdep : ∀ σ σ' : U ≃ V, (∀ u ∈ D, σ u = σ' u) → F σ = F σ')
    (hlip : ∀ σ ∈ coloredBij cU cV, ∀ v w, cV v = cV w →
      F (σ.trans (Equiv.swap v w)) - F σ ≤ c)
    (ht : 0 ≤ t) (hpos : 0 < (D.card : ℝ) * c ^ 2) :
    (((coloredBij cU cV).filter
        (fun σ => F σ ≤ favg (coloredBij cU cV) F - t)).card : ℝ) ≤
      Real.exp (-2 * t ^ 2 / (D.card * c ^ 2)) * (coloredBij cU cV).card := by
  have hneg : favg (coloredBij cU cV) (fun σ => -F σ) = -favg (coloredBij cU cV) F := by
    rw [favg, favg, Finset.sum_neg_distrib, neg_div]
  have h := card_ge_le_of_swap_lipschitz cU cV (fun σ => -F σ) D c t
    (fun σ σ' hσ => by rw [hdep σ σ' hσ])
    (fun σ hσ v w hvw => by
      have h1 := hlip (σ.trans (Equiv.swap v w)) (trans_swap_mem_coloredBij hσ hvw) v w hvw
      rw [Equiv.trans_assoc, Equiv.swap_swap, Equiv.trans_refl] at h1
      linarith)
    ht hpos
  rw [hneg] at h
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) h
  intro σ hσ
  rw [Finset.mem_filter] at hσ ⊢
  exact ⟨hσ.1, by linarith [hσ.2]⟩

end Concentration

/- ### The values of a bijection at several places -/

section Values

variable {U V C : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  [DecidableEq C]

/-- The values that the place `u` can take when the pairs of `M` are fixed: the values of the
colour of `u` that `M` does not use. -/
def freeVals (cU : U → C) (cV : V → C) (M : Finset (U × V)) (u : U) : Finset V :=
  univ.filter (fun w => cV w = cU u ∧ ∀ q ∈ M, q.2 ≠ w)

theorem mem_freeVals {cU : U → C} {cV : V → C} {M : Finset (U × V)} {u : U} {w : V} :
    w ∈ freeVals cU cV M u ↔ cV w = cU u ∧ ∀ q ∈ M, q.2 ≠ w := by
  simp [freeVals]

/-- Fixing the value of one more place divides the number of bijections by the number of free
values. -/
theorem card_canon_eq_mul (cU : U → C) (cV : V → C) (M : Finset (U × V)) (u : U)
    (huM : ∀ p ∈ M, p.1 ≠ u) {w : V} (hw : w ∈ freeVals cU cV M u) :
    (coloredBij cU cV ∩ canon M).card =
      (freeVals cU cV M u).card * (coloredBij cU cV ∩ canon (insert (u, w) M)).card := by
  have hval : ∀ σ ∈ coloredBij cU cV ∩ canon M, σ u ∈ freeVals cU cV M u ∧
      σ ∈ coloredBij cU cV ∩ canon (insert (u, σ u) M) := by
    intro σ hσ
    rw [Finset.mem_inter] at hσ
    refine ⟨mem_freeVals.2 ⟨(mem_coloredBij.1 hσ.1) u, fun q hq h => ?_⟩, ?_⟩
    · exact huM q hq (σ.injective (((mem_canon.1 hσ.2) q hq).trans h))
    · rw [Finset.mem_inter, mem_canon_insert]
      exact ⟨hσ.1, rfl, hσ.2⟩
  have hunion : coloredBij cU cV ∩ canon M = (freeVals cU cV M u).biUnion
      (fun w' => coloredBij cU cV ∩ canon (insert (u, w') M)) := by
    ext σ
    rw [Finset.mem_biUnion]
    constructor
    · intro hσ
      exact ⟨σ u, (hval σ hσ).1, (hval σ hσ).2⟩
    · rintro ⟨w', _, hσ⟩
      rw [Finset.mem_inter, mem_canon_insert] at hσ
      exact Finset.mem_inter.2 ⟨hσ.1, hσ.2.2⟩
  have hdisj : ∀ w₁ ∈ freeVals cU cV M u, ∀ w₂ ∈ freeVals cU cV M u, w₁ ≠ w₂ →
      Disjoint (coloredBij cU cV ∩ canon (insert (u, w₁) M))
        (coloredBij cU cV ∩ canon (insert (u, w₂) M)) := by
    intro w₁ _ w₂ _ hne
    rw [Finset.disjoint_left]
    intro σ hσ hσ'
    rw [Finset.mem_inter, mem_canon_insert] at hσ hσ'
    exact hne (hσ.2.1.symm.trans hσ'.2.1)
  have hcardeq : ∀ w' ∈ freeVals cU cV M u,
      (coloredBij cU cV ∩ canon (insert (u, w') M)).card =
        (coloredBij cU cV ∩ canon (insert (u, w) M)).card := by
    intro w' hw'
    have h1 := mem_freeVals.1 hw
    have h2 := mem_freeVals.1 hw'
    exact Finset.card_bij' (fun σ _ => σ.trans (Equiv.swap w' w))
      (fun σ _ => σ.trans (Equiv.swap w w'))
      (fun σ hσ => trans_swap_mem_canon_insert cU cV (h2.1.trans h1.1.symm) huM h1.2 hσ)
      (fun σ hσ => trans_swap_mem_canon_insert cU cV (h1.1.trans h2.1.symm) huM h2.2 hσ)
      (fun σ _ => trans_swap_trans_swap σ w' w) (fun σ _ => trans_swap_trans_swap σ w w')
  rw [hunion, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcardeq, Finset.sum_const,
    smul_eq_mul]

variable {ι : Type*} [DecidableEq ι]

/-- The pairs `(e i, t i)` with `i ∈ I`. -/
def pairsOn (e : ι → U) (t : ι → V) (I : Finset ι) : Finset (U × V) :=
  I.image (fun i => (e i, t i))

omit [DecidableEq ι] in
theorem mem_canon_pairsOn {e : ι → U} {t : ι → V} {I : Finset ι} {σ : U ≃ V} :
    σ ∈ canon (pairsOn e t I) ↔ ∀ i ∈ I, σ (e i) = t i := by
  simp [mem_canon, pairsOn]

omit [Fintype U] [Fintype V] in
theorem pairsOn_insert (e : ι → U) (t : ι → V) (i : ι) (I : Finset ι) :
    pairsOn e t (insert i I) = insert (e i, t i) (pairsOn e t I) := by
  simp [pairsOn, Finset.image_insert]

omit [DecidableEq ι] in
/-- The number of free values of a place depends only on the colours of the places that are
already fixed. -/
theorem card_freeVals_pairsOn (cU : U → C) (cV : V → C) (e : ι → U) (t : ι → V)
    (I : Finset ι) (u : U) (ht : Set.InjOn t I) (hcol : ∀ i ∈ I, cV (t i) = cU (e i)) :
    (freeVals cU cV (pairsOn e t I) u).card + (I.filter (fun i => cU (e i) = cU u)).card =
      (univ.filter (fun w => cV w = cU u)).card := by
  have hsplit : univ.filter (fun w => cV w = cU u) =
      freeVals cU cV (pairsOn e t I) u ∪ (I.filter (fun i => cU (e i) = cU u)).image t := by
    ext w
    rw [Finset.mem_union, Finset.mem_filter, mem_freeVals, Finset.mem_image]
    constructor
    · rintro ⟨-, hw⟩
      by_cases hfree : ∀ q ∈ pairsOn e t I, q.2 ≠ w
      · exact Or.inl ⟨hw, hfree⟩
      · push Not at hfree
        obtain ⟨q, hq, hqw⟩ := hfree
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
        exact Or.inr ⟨i, Finset.mem_filter.2 ⟨hi, by
          rw [← hcol i hi]
          exact (congrArg cV hqw).trans hw⟩, hqw⟩
    · rintro (⟨hw, -⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨Finset.mem_univ _, hw⟩
      · rw [Finset.mem_filter] at hi
        exact ⟨Finset.mem_univ _, (hcol i hi.1).trans hi.2⟩
  have hdisj : Disjoint (freeVals cU cV (pairsOn e t I) u)
      ((I.filter (fun i => cU (e i) = cU u)).image t) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hw'
    exact (mem_freeVals.1 hw).2 (e i, t i)
      (Finset.mem_image.2 ⟨i, (Finset.mem_filter.1 hi).1, rfl⟩) rfl
  rw [hsplit, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn (ht.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]

/-- **Uniformity.** Two assignments of values to the places `e i`, `i ∈ I`, that are injective
and respect the colours are contained in the same number of colour-respecting bijections. -/
theorem card_canon_pairsOn_eq (cU : U → C) (cV : V → C) (e : ι → U) (I : Finset ι)
    (he : Set.InjOn e I) :
    ∀ t t' : ι → V, Set.InjOn t I → (∀ i ∈ I, cV (t i) = cU (e i)) →
      Set.InjOn t' I → (∀ i ∈ I, cV (t' i) = cU (e i)) →
      (coloredBij cU cV ∩ canon (pairsOn e t I)).card =
        (coloredBij cU cV ∩ canon (pairsOn e t' I)).card := by
  induction I using Finset.induction_on with
  | empty =>
    intro t t' _ _ _ _
    simp [pairsOn]
  | insert i I' hi ih =>
    intro t t' ht hcol ht' hcol'
    have hsub : (I' : Set ι) ⊆ ((insert i I' : Finset ι) : Set ι) :=
      Finset.coe_subset.2 (Finset.subset_insert i I')
    have hiI : i ∈ ((insert i I' : Finset ι) : Set ι) :=
      Finset.mem_coe.2 (Finset.mem_insert_self i I')
    have IH := ih (he.mono hsub) t t' (ht.mono hsub)
      (fun j hj => hcol j (Finset.mem_insert_of_mem hj)) (ht'.mono hsub)
      (fun j hj => hcol' j (Finset.mem_insert_of_mem hj))
    have hnew : ∀ s : ι → V, ∀ p ∈ pairsOn e s I', p.1 ≠ e i := by
      intro s p hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
      intro h
      have hji : j = i := he (hsub (Finset.mem_coe.2 hj)) hiI h
      exact hi (hji ▸ hj)
    have hfree : ∀ s : ι → V, Set.InjOn s ((insert i I' : Finset ι) : Set ι) →
        (∀ j ∈ insert i I', cV (s j) = cU (e j)) →
        s i ∈ freeVals cU cV (pairsOn e s I') (e i) := by
      intro s hs hcs
      rw [mem_freeVals]
      refine ⟨hcs i (Finset.mem_insert_self i I'), fun q hq h => ?_⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hq
      have hji : j = i := hs (hsub (Finset.mem_coe.2 hj)) hiI h
      exact hi (hji ▸ hj)
    have h1 := card_canon_eq_mul cU cV (pairsOn e t I') (e i) (hnew t) (hfree t ht hcol)
    have h2 := card_canon_eq_mul cU cV (pairsOn e t' I') (e i) (hnew t') (hfree t' ht' hcol')
    have h3 := card_freeVals_pairsOn cU cV e t I' (e i) (ht.mono hsub)
      (fun j hj => hcol j (Finset.mem_insert_of_mem hj))
    have h4 := card_freeVals_pairsOn cU cV e t' I' (e i) (ht'.mono hsub)
      (fun j hj => hcol' j (Finset.mem_insert_of_mem hj))
    have hd : (freeVals cU cV (pairsOn e t I') (e i)).card =
        (freeVals cU cV (pairsOn e t' I') (e i)).card := by omega
    have hdpos : 0 < (freeVals cU cV (pairsOn e t I') (e i)).card :=
      Finset.card_pos.2 ⟨t i, hfree t ht hcol⟩
    rw [pairsOn_insert, pairsOn_insert]
    rw [h1, h2, ← hd] at IH
    exact Nat.eq_of_mul_eq_mul_left hdpos IH

variable [Fintype ι]

/-- The tuples of values that a colour-respecting bijection can take at the places `e i`. -/
def validTuples (cU : U → C) (cV : V → C) (e : ι → U) : Finset (ι → V) :=
  univ.filter (fun t => Function.Injective t ∧ ∀ i, cV (t i) = cU (e i))

omit [Fintype U] [DecidableEq U] in
theorem mem_validTuples {cU : U → C} {cV : V → C} {e : ι → U} {t : ι → V} :
    t ∈ validTuples cU cV e ↔ Function.Injective t ∧ ∀ i, cV (t i) = cU (e i) := by
  simp [validTuples]

theorem evalAt_mem_validTuples (cU : U → C) (cV : V → C) (e : ι → U)
    (he : Function.Injective e) {σ : U ≃ V} (hσ : σ ∈ coloredBij cU cV) :
    (fun i => σ (e i)) ∈ validTuples cU cV e := by
  rw [mem_validTuples]
  exact ⟨σ.injective.comp he, fun i => (mem_coloredBij.1 hσ) (e i)⟩

omit [DecidableEq ι] in
theorem filter_evalAt_eq (cU : U → C) (cV : V → C) (e : ι → U) (t : ι → V) :
    (coloredBij cU cV).filter (fun σ => (fun i => σ (e i)) = t) =
      coloredBij cU cV ∩ canon (pairsOn e t univ) := by
  ext σ
  rw [Finset.mem_filter, Finset.mem_inter, mem_canon_pairsOn, funext_iff]
  simp

/-- **The values at the places `e i` are uniform on the valid tuples.** For every set `B` of
tuples, the proportion of the colour-respecting bijections whose tuple of values lies in `B`
equals the proportion of `B` among the valid tuples. -/
theorem card_filter_evalAt_mul (cU : U → C) (cV : V → C) (e : ι → U)
    (he : Function.Injective e) (B : Finset (ι → V)) :
    ((coloredBij cU cV).filter (fun σ => (fun i => σ (e i)) ∈ B)).card *
        (validTuples cU cV e).card =
      (B ∩ validTuples cU cV e).card * (coloredBij cU cV).card := by
  have huni : ∀ t ∈ validTuples cU cV e, ∀ t' ∈ validTuples cU cV e,
      ((coloredBij cU cV).filter (fun σ => (fun i => σ (e i)) = t)).card =
        ((coloredBij cU cV).filter (fun σ => (fun i => σ (e i)) = t')).card := by
    intro t ht t' ht'
    rw [mem_validTuples] at ht ht'
    rw [filter_evalAt_eq, filter_evalAt_eq]
    exact card_canon_pairsOn_eq cU cV e univ he.injOn t t' ht.1.injOn (fun i _ => ht.2 i)
      ht'.1.injOn (fun i _ => ht'.2 i)
  have h1 : (coloredBij cU cV).card = ∑ t ∈ validTuples cU cV e,
      ((coloredBij cU cV).filter (fun σ => (fun i => σ (e i)) = t)).card :=
    Finset.card_eq_sum_card_fiberwise (fun σ hσ => evalAt_mem_validTuples cU cV e he hσ)
  have h2 : ((coloredBij cU cV).filter (fun σ => (fun i => σ (e i)) ∈ B)).card =
      ∑ t ∈ B ∩ validTuples cU cV e,
        (((coloredBij cU cV).filter (fun σ => (fun i => σ (e i)) ∈ B)).filter
          (fun σ => (fun i => σ (e i)) = t)).card :=
    Finset.card_eq_sum_card_fiberwise (fun σ hσ => by
      have hσ' := Finset.mem_filter.1 (Finset.mem_coe.1 hσ)
      exact Finset.mem_coe.2
        (Finset.mem_inter.2 ⟨hσ'.2, evalAt_mem_validTuples cU cV e he hσ'.1⟩))
  have hfib : ∀ t ∈ B ∩ validTuples cU cV e,
      (((coloredBij cU cV).filter (fun σ => (fun i => σ (e i)) ∈ B)).filter
        (fun σ => (fun i => σ (e i)) = t)).card =
      ((coloredBij cU cV).filter (fun σ => (fun i => σ (e i)) = t)).card := by
    intro t ht
    congr 1
    ext σ
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h, -⟩, h'⟩
      exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨⟨h, h' ▸ (Finset.mem_inter.1 ht).1⟩, h'⟩
  rw [Finset.sum_congr rfl hfib] at h2
  by_cases hne : (validTuples cU cV e).Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    rw [Finset.sum_congr rfl (fun t ht => huni t ht t₀ ht₀), Finset.sum_const, smul_eq_mul]
      at h1
    rw [Finset.sum_congr rfl (fun t ht => huni t (Finset.mem_inter.1 ht).2 t₀ ht₀),
      Finset.sum_const, smul_eq_mul] at h2
    rw [h1, h2]
    ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp

omit [Fintype U] [DecidableEq U] in
/-- The values that one coordinate of a valid tuple can take when the other coordinates are
fixed: the values of the right colour that the other coordinates do not use. -/
theorem update_mem_validTuples_iff (cU : U → C) (cV : V → C) (e : ι → U) {t : ι → V}
    (ht : t ∈ validTuples cU cV e) (i : ι) (x : V) :
    Function.update t i x ∈ validTuples cU cV e ↔
      cV x = cU (e i) ∧ ∀ j, j ≠ i → t j ≠ x := by
  rw [mem_validTuples] at ht ⊢
  constructor
  · rintro ⟨hinj, hcol⟩
    refine ⟨?_, fun j hj h => ?_⟩
    · have := hcol i
      rwa [Function.update_self] at this
    · have hji : j = i := hinj (by
        rw [Function.update_of_ne hj, Function.update_self]
        exact h)
      exact hj hji
  · rintro ⟨hx, hne⟩
    refine ⟨fun a b hab => ?_, fun j => ?_⟩
    · by_cases ha : a = i
      · by_cases hb : b = i
        · rw [ha, hb]
        · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
          exact absurd hab.symm (hne b hb)
      · by_cases hb : b = i
        · rw [hb, Function.update_self, Function.update_of_ne ha] at hab
          exact absurd hab (hne a ha)
        · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
          exact ht.1 hab
    · by_cases hj : j = i
      · rw [hj, Function.update_self]
        exact hx
      · rw [Function.update_of_ne hj]
        exact ht.2 j

end Values

/- ### The local lemma for events that depend on the values at few places -/

theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ x i)
    (h1 : ∀ i ∈ s, x i ≤ 1) : 1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have IH := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, x i :=
      Finset.sum_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have h2 := mul_le_mul_of_nonneg_left IH (sub_nonneg.2 ha1)
    nlinarith [mul_nonneg ha0 hs0]

theorem exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h2 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    calc (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
      _ = 1 / 2 := by norm_num
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (show (0 : ℝ) ≤ 1 - 2 * x by linarith) (show (0 : ℝ) ≤ 2 * x by linarith) (by ring)
  have harg : (1 - 2 * x) • (0 : ℝ) + (2 * x) • (-1 : ℝ) = -2 * x := by
    simp only [smul_eq_mul]
    ring
  rw [harg] at hconv
  simp only [smul_eq_mul, Real.exp_zero] at hconv
  nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * x by linarith)]

theorem exp_neg_two_mul_sum_le_prod {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ x i) (h1 : ∀ i ∈ s, x i ≤ 1 / 2) :
    Real.exp (-2 * ∑ i ∈ s, x i) ≤ ∏ i ∈ s, (1 - x i) := by
  rw [Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le)
    (fun i hi => exp_neg_two_mul_le_one_sub (h0 i hi) (h1 i hi))

section Events

variable {U V C : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  [DecidableEq C]

/-- Two sets of pairs conflict if a pair of the first and a pair of the second agree in exactly
one coordinate. -/
def Conflict (M N : Finset (U × V)) : Prop :=
  ∃ p ∈ M, ∃ q ∈ N, ¬(q.1 = p.1 ↔ q.2 = p.2)

instance (M N : Finset (U × V)) : Decidable (Conflict M N) := by
  unfold Conflict
  infer_instance

/-- **The local lemma for families of canonical events.** Every index `i` has a family `𝔐 i` of
matchings and a factor `lam i`; the canonical event of `M ∈ 𝔐 i` gets the weight `lam i` times
its probability. If all weights are at most `1 / 2`, and for every `M ∈ 𝔐 i` the weights of the
conflicting events add up to at most `τ i`, where `lam i * (1 - τ i) ≥ 1` or
`lam i * exp (-2 τ i) ≥ 1`, then some colour-respecting bijection avoids all canonical events. -/
theorem exists_coloredBij_avoiding_families {I : Type*} [Fintype I] [DecidableEq I]
    (cU : U → C) (cV : V → C) (hne : (coloredBij cU cV).Nonempty)
    (𝔐 : I → Finset (Finset (U × V))) (lam τ : I → ℝ)
    (hM : ∀ i, ∀ M ∈ 𝔐 i, ∀ p ∈ M, ∀ q ∈ M, (p.1 = q.1 ↔ p.2 = q.2))
    (hcol : ∀ i, ∀ M ∈ 𝔐 i, ∀ p ∈ M, cV p.2 = cU p.1)
    (hlam : ∀ i, 0 ≤ lam i)
    (hhalf : ∀ i, ∀ M ∈ 𝔐 i, lam i * ((coloredBij cU cV ∩ canon M).card : ℝ) ≤
      (coloredBij cU cV).card / 2)
    (hsum : ∀ i, ∀ M ∈ 𝔐 i, ∑ j, lam j * ∑ M' ∈ (𝔐 j).filter (fun M' => Conflict M M'),
      ((coloredBij cU cV ∩ canon M').card : ℝ) ≤ τ i * (coloredBij cU cV).card)
    (hτ : ∀ i, 1 ≤ lam i * (1 - τ i) ∨ 1 ≤ lam i * Real.exp (-2 * τ i)) :
    ∃ σ ∈ coloredBij cU cV, ∀ i, ∀ M ∈ 𝔐 i, σ ∉ canon M := by
  classical
  have hScpos : (0 : ℝ) < (coloredBij cU cV).card := by exact_mod_cast hne.card_pos
  obtain ⟨x, hx⟩ : ∃ x : (Σ i, {M // M ∈ 𝔐 i}) → ℝ, ∀ a, x a =
      lam a.1 * ((coloredBij cU cV ∩ canon a.2.1).card : ℝ) / (coloredBij cU cV).card :=
    ⟨_, fun _ => rfl⟩
  have hx0 : ∀ a, 0 ≤ x a := fun a => by
    rw [hx]
    exact div_nonneg (mul_nonneg (hlam a.1) (Nat.cast_nonneg _)) hScpos.le
  have hxhalf : ∀ a, x a ≤ 1 / 2 := fun a => by
    rw [hx, div_le_iff₀ hScpos]
    have := hhalf a.1 a.2.1 a.2.2
    linarith
  have hsumx : ∀ a : (Σ i, {M // M ∈ 𝔐 i}),
      ∑ b ∈ univ.filter (fun b : (Σ i, {M // M ∈ 𝔐 i}) => Conflict a.2.1 b.2.1), x b ≤
        τ a.1 := by
    intro a
    have h1 : ∑ b ∈ univ.filter (fun b : (Σ i, {M // M ∈ 𝔐 i}) => Conflict a.2.1 b.2.1),
        x b = ∑ j, ∑ M' ∈ (𝔐 j).filter (fun M' => Conflict a.2.1 M'),
          lam j * ((coloredBij cU cV ∩ canon M').card : ℝ) / (coloredBij cU cV).card := by
      rw [Finset.sum_filter, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_filter]
      simp only [hx]
      exact Finset.sum_coe_sort (𝔐 j) (fun M' => if Conflict a.2.1 M' then
        lam j * ((coloredBij cU cV ∩ canon M').card : ℝ) / (coloredBij cU cV).card else 0)
    have h3 : ∑ j, ∑ M' ∈ (𝔐 j).filter (fun M' => Conflict a.2.1 M'),
        lam j * ((coloredBij cU cV ∩ canon M').card : ℝ) / (coloredBij cU cV).card =
        (∑ j, lam j * ∑ M' ∈ (𝔐 j).filter (fun M' => Conflict a.2.1 M'),
          ((coloredBij cU cV ∩ canon M').card : ℝ)) / (coloredBij cU cV).card := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
    rw [h1, h3, div_le_iff₀ hScpos]
    exact hsum a.1 a.2.1 a.2.2
  obtain ⟨σ, hσS, hσ⟩ := exists_coloredBij_avoiding cU cV hne
    (fun a : (Σ i, {M // M ∈ 𝔐 i}) => a.2.1) x hx0
    (fun a => lt_of_le_of_lt (hxhalf a) (by norm_num))
    (fun a => hM a.1 a.2.1 a.2.2) (fun a => hcol a.1 a.2.1 a.2.2)
    (fun a => univ.filter (fun b : (Σ i, {M // M ∈ 𝔐 i}) => Conflict a.2.1 b.2.1))
    (fun a b hb p hp q hq => by
      by_contra hcon
      exact hb (Finset.mem_filter.2 ⟨Finset.mem_univ _, p, hp, q, hq, hcon⟩))
    (fun a => by
      have hP : 1 ≤ lam a.1 * ∏ b ∈ univ.filter
          (fun b : (Σ i, {M // M ∈ 𝔐 i}) => Conflict a.2.1 b.2.1), (1 - x b) := by
        have hs := hsumx a
        rcases hτ a.1 with h | h
        · have h4 := one_sub_sum_le_prod (univ.filter
            (fun b : (Σ i, {M // M ∈ 𝔐 i}) => Conflict a.2.1 b.2.1)) x (fun b _ => hx0 b)
            (fun b _ => (hxhalf b).trans (by norm_num))
          have h5 : 1 - τ a.1 ≤ ∏ b ∈ univ.filter
              (fun b : (Σ i, {M // M ∈ 𝔐 i}) => Conflict a.2.1 b.2.1), (1 - x b) := by
            linarith
          exact h.trans (mul_le_mul_of_nonneg_left h5 (hlam a.1))
        · have h4 := exp_neg_two_mul_sum_le_prod (univ.filter
            (fun b : (Σ i, {M // M ∈ 𝔐 i}) => Conflict a.2.1 b.2.1)) x (fun b _ => hx0 b)
            (fun b _ => hxhalf b)
          have h5 : Real.exp (-2 * τ a.1) ≤ ∏ b ∈ univ.filter
              (fun b : (Σ i, {M // M ∈ 𝔐 i}) => Conflict a.2.1 b.2.1), (1 - x b) :=
            (Real.exp_le_exp.2 (by linarith)).trans h4
          exact h.trans (mul_le_mul_of_nonneg_left h5 (hlam a.1))
      have hc0 : (0 : ℝ) ≤ ((coloredBij cU cV ∩ canon a.2.1).card : ℝ) := Nat.cast_nonneg _
      have hne' := hScpos.ne'
      have heq : x a * (∏ b ∈ univ.filter
          (fun b : (Σ i, {M // M ∈ 𝔐 i}) => Conflict a.2.1 b.2.1), (1 - x b)) *
          (coloredBij cU cV).card = ((coloredBij cU cV ∩ canon a.2.1).card : ℝ) *
          (lam a.1 * ∏ b ∈ univ.filter
            (fun b : (Σ i, {M // M ∈ 𝔐 i}) => Conflict a.2.1 b.2.1), (1 - x b)) := by
        rw [hx a]
        field_simp
      rw [heq]
      nlinarith [mul_le_mul_of_nonneg_left hP hc0])
  exact ⟨σ, hσS, fun i M hMi => hσ ⟨i, ⟨M, hMi⟩⟩⟩

/-- **The local lemma for events that depend on the values at few places.** The event `Bad i`
depends only on the values of the bijection at the places of `D i`, and it has a factor
`lam i`. Take any `σ₀` in the event. If `lam i` times the probability that a bijection agrees
with `σ₀` on `D i` is at most `1 / 2`, and the factors times the probabilities of the events
"`Bad j` holds and the values on `D j` conflict with the values of `σ₀` on `D i`" add up to at
most `τ i`, where `lam i * (1 - τ i) ≥ 1` or `lam i * exp (-2 τ i) ≥ 1`, then some
colour-respecting bijection avoids all events. -/
theorem exists_coloredBij_avoiding_events {I : Type*} [Fintype I] [DecidableEq I]
    (cU : U → C) (cV : V → C) (hne : (coloredBij cU cV).Nonempty)
    (D : I → Finset U) (Bad : I → (U ≃ V) → Prop) [∀ i, DecidablePred (Bad i)]
    (hBad : ∀ i σ σ', (∀ u ∈ D i, σ u = σ' u) → (Bad i σ ↔ Bad i σ'))
    (lam τ : I → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (hhalf : ∀ i, ∀ σ₀ ∈ coloredBij cU cV, Bad i σ₀ →
      lam i * (((coloredBij cU cV).filter (fun σ => ∀ u ∈ D i, σ u = σ₀ u)).card : ℝ) ≤
        (coloredBij cU cV).card / 2)
    (hsum : ∀ i, ∀ σ₀ ∈ coloredBij cU cV, Bad i σ₀ →
      ∑ j, lam j * (((coloredBij cU cV).filter (fun σ => Bad j σ ∧
        ∃ u ∈ D i, ∃ u' ∈ D j, ¬(u' = u ↔ σ u' = σ₀ u))).card : ℝ) ≤
        τ i * (coloredBij cU cV).card)
    (hτ : ∀ i, 1 ≤ lam i * (1 - τ i) ∨ 1 ≤ lam i * Real.exp (-2 * τ i)) :
    ∃ σ ∈ coloredBij cU cV, ∀ i, ¬ Bad i σ := by
  classical
  -- the canonical event of the values of `σ₀` on `D`
  have hcanon : ∀ (Dset : Finset U) (σ₀ : U ≃ V),
      coloredBij cU cV ∩ canon (pairsOn (fun u => u) (fun u => σ₀ u) Dset) =
        (coloredBij cU cV).filter (fun σ => ∀ u ∈ Dset, σ u = σ₀ u) := by
    intro Dset σ₀
    ext σ
    rw [Finset.mem_inter, Finset.mem_filter, mem_canon_pairsOn]
  have hconf : ∀ (i j : I) (σ₀ σ : U ≃ V),
      Conflict (pairsOn (fun u => u) (fun u => σ₀ u) (D i))
        (pairsOn (fun u => u) (fun u => σ u) (D j)) ↔
      ∃ u ∈ D i, ∃ u' ∈ D j, ¬(u' = u ↔ σ u' = σ₀ u) := by
    intro i j σ₀ σ
    unfold Conflict pairsOn
    constructor
    · rintro ⟨p, hp, q, hq, h⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hq
      exact ⟨u, hu, u', hu', h⟩
    · rintro ⟨u, hu, u', hu', h⟩
      exact ⟨(u, σ₀ u), Finset.mem_image.2 ⟨u, hu, rfl⟩, (u', σ u'),
        Finset.mem_image.2 ⟨u', hu', rfl⟩, h⟩
  have hpairs : ∀ (Dset : Finset U) (σ σ' : U ≃ V), (∀ u ∈ Dset, σ u = σ' u) →
      pairsOn (fun u => u) (fun u => σ u) Dset = pairsOn (fun u => u) (fun u => σ' u) Dset := by
    intro Dset σ σ' h
    unfold pairsOn
    exact Finset.image_congr (fun u hu => by
      have h1 := h u (Finset.mem_coe.1 hu)
      simp only [h1])
  obtain ⟨σ, hσS, hσ⟩ := exists_coloredBij_avoiding_families cU cV hne
    (fun i => ((coloredBij cU cV).filter (Bad i)).image
      (fun σ₀ => pairsOn (fun u => u) (fun u => σ₀ u) (D i))) lam τ
    (by
      intro i M hMi p hp q hq
      obtain ⟨σ₀, -, rfl⟩ := Finset.mem_image.1 hMi
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨u', -, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨fun h => congrArg σ₀ h, fun h => σ₀.injective h⟩)
    (by
      intro i M hMi p hp
      obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_image.1 hMi
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hp
      exact (mem_coloredBij.1 (Finset.mem_filter.1 hσ₀).1) u)
    hlam
    (by
      intro i M hMi
      obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_image.1 hMi
      rw [hcanon]
      exact hhalf i σ₀ (Finset.mem_filter.1 hσ₀).1 (Finset.mem_filter.1 hσ₀).2)
    (by
      intro i M hMi
      obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_image.1 hMi
      refine le_trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hlam j))
        (hsum i σ₀ (Finset.mem_filter.1 hσ₀).1 (Finset.mem_filter.1 hσ₀).2)
      -- the canonical events of one family are pairwise disjoint
      have hdisj : ∀ M₁ ∈ (((coloredBij cU cV).filter (Bad j)).image
          (fun σ₁ => pairsOn (fun u => u) (fun u => σ₁ u) (D j))).filter
            (fun M' => Conflict (pairsOn (fun u => u) (fun u => σ₀ u) (D i)) M'),
          ∀ M₂ ∈ (((coloredBij cU cV).filter (Bad j)).image
          (fun σ₁ => pairsOn (fun u => u) (fun u => σ₁ u) (D j))).filter
            (fun M' => Conflict (pairsOn (fun u => u) (fun u => σ₀ u) (D i)) M'),
          M₁ ≠ M₂ → Disjoint (coloredBij cU cV ∩ canon M₁) (coloredBij cU cV ∩ canon M₂) := by
        intro M₁ hM₁ M₂ hM₂ hne'
        obtain ⟨σ₁, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hM₁).1
        obtain ⟨σ₂, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hM₂).1
        rw [Finset.disjoint_left]
        intro σ h1 h2
        rw [Finset.mem_inter, mem_canon_pairsOn] at h1 h2
        exact hne' (hpairs (D j) σ₁ σ₂ fun u hu => (h1.2 u hu).symm.trans (h2.2 u hu))
      have hcard := Finset.card_biUnion hdisj
      have hsub : ((((coloredBij cU cV).filter (Bad j)).image
          (fun σ₁ => pairsOn (fun u => u) (fun u => σ₁ u) (D j))).filter
            (fun M' => Conflict (pairsOn (fun u => u) (fun u => σ₀ u) (D i)) M')).biUnion
          (fun M' => coloredBij cU cV ∩ canon M') ⊆
          (coloredBij cU cV).filter (fun σ => Bad j σ ∧
            ∃ u ∈ D i, ∃ u' ∈ D j, ¬(u' = u ↔ σ u' = σ₀ u)) := by
        intro σ hσ
        obtain ⟨M', hM', hσM'⟩ := Finset.mem_biUnion.1 hσ
        rw [Finset.mem_filter] at hM'
        obtain ⟨σ₁, hσ₁, rfl⟩ := Finset.mem_image.1 hM'.1
        rw [Finset.mem_inter, mem_canon_pairsOn] at hσM'
        rw [Finset.mem_filter]
        refine ⟨hσM'.1, (hBad j σ σ₁ hσM'.2).2 (Finset.mem_filter.1 hσ₁).2, ?_⟩
        rw [← hconf, hpairs (D j) σ σ₁ hσM'.2]
        exact hM'.2
      have h6 := Finset.card_le_card hsub
      rw [hcard] at h6
      exact_mod_cast h6)
    hτ
  refine ⟨σ, hσS, fun i hbad => ?_⟩
  refine hσ i (pairsOn (fun u => u) (fun u => σ u) (D i))
    (Finset.mem_image.2 ⟨σ, Finset.mem_filter.2 ⟨hσS, hbad⟩, rfl⟩) ?_
  rw [mem_canon_pairsOn]
  exact fun u _ => rfl

end Events

/- ### A subset that meets given sets in about the expected proportion -/

section Subsets

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

theorem mem_canon_pair {u w : Z} {σ : Z ≃ Z} :
    σ ∈ canon (insert (u, w) (∅ : Finset (Z × Z))) ↔ σ u = w := by
  rw [mem_canon_insert]
  simp [mem_canon]

/-- For a uniformly random bijection of `Z`, the value at a given place is uniform. -/
theorem card_filter_apply_mem_mul (u : Z) (A : Finset Z) :
    ((coloredBij (fun _ : Z => ()) (fun _ : Z => ())).filter (fun σ => σ u ∈ A)).card *
        Fintype.card Z =
      A.card * (coloredBij (fun _ : Z => ()) (fun _ : Z => ())).card := by
  have hone : ∀ w : Z, (coloredBij (fun _ : Z => ()) (fun _ : Z => ()) ∩
      canon (insert (u, w) (∅ : Finset (Z × Z)))).card * Fintype.card Z =
      (coloredBij (fun _ : Z => ()) (fun _ : Z => ())).card := by
    intro w
    have h := card_canon_eq_mul (fun _ : Z => ()) (fun _ : Z => ()) (∅ : Finset (Z × Z)) u
      (by simp) (w := w) (by simp [mem_freeVals])
    have hfree : freeVals (fun _ : Z => ()) (fun _ : Z => ()) (∅ : Finset (Z × Z)) u =
        univ := by
      ext z
      simp [mem_freeVals]
    have hcan : canon (∅ : Finset (Z × Z)) = univ := by
      ext σ
      simp [mem_canon]
    rw [hfree, hcan, Finset.inter_univ, Finset.card_univ] at h
    rw [h, mul_comm]
  have hsplit : (coloredBij (fun _ : Z => ()) (fun _ : Z => ())).filter (fun σ => σ u ∈ A) =
      A.biUnion (fun w => coloredBij (fun _ : Z => ()) (fun _ : Z => ()) ∩
        canon (insert (u, w) (∅ : Finset (Z × Z)))) := by
    ext σ
    rw [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hσ, hA⟩
      exact ⟨σ u, hA, Finset.mem_inter.2 ⟨hσ, mem_canon_pair.2 rfl⟩⟩
    · rintro ⟨w, hw, hσ⟩
      rw [Finset.mem_inter, mem_canon_pair] at hσ
      exact ⟨hσ.1, hσ.2 ▸ hw⟩
  have hdisj : ∀ w ∈ A, ∀ w' ∈ A, w ≠ w' →
      Disjoint (coloredBij (fun _ : Z => ()) (fun _ : Z => ()) ∩
          canon (insert (u, w) (∅ : Finset (Z × Z))))
        (coloredBij (fun _ : Z => ()) (fun _ : Z => ()) ∩
          canon (insert (u, w') (∅ : Finset (Z × Z)))) := by
    intro w _ w' _ hne
    rw [Finset.disjoint_left]
    intro σ h1 h2
    rw [Finset.mem_inter, mem_canon_pair] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [hsplit, Finset.card_biUnion hdisj, Finset.sum_mul,
    Finset.sum_congr rfl (fun w _ => hone w), Finset.sum_const, smul_eq_mul]

/-- **A subset that meets given sets in about the expected proportion.** Let every set `A k`
have at most the proportion `α` of `Z`. If the number of the sets times
`exp (-2 t ^ 2 / w₁)` is less than `1`, then some set `W₀` of `w₁` elements meets every `A k`
in fewer than `α w₁ + t` elements. -/
theorem exists_finset_card_inter_lt {κ : Type*} [Fintype κ] (w₁ : ℕ)
    (hw₁ : w₁ ≤ Fintype.card Z) (hw₁pos : 0 < w₁) (A : κ → Finset Z) (α t : ℝ) (ht : 0 ≤ t)
    (hA : ∀ k, ((A k).card : ℝ) ≤ α * Fintype.card Z)
    (hsum : (Fintype.card κ : ℝ) * Real.exp (-2 * t ^ 2 / w₁) < 1) :
    ∃ W₀ : Finset Z, W₀.card = w₁ ∧ ∀ k, ((A k ∩ W₀).card : ℝ) < α * w₁ + t := by
  classical
  have hSne : (coloredBij (fun _ : Z => ()) (fun _ : Z => ())).Nonempty :=
    ⟨Equiv.refl Z, mem_coloredBij.2 fun _ => rfl⟩
  have hSpos : (0 : ℝ) < (coloredBij (fun _ : Z => ()) (fun _ : Z => ())).card := by
    exact_mod_cast hSne.card_pos
  obtain ⟨D, -, hD⟩ := Finset.exists_subset_card_eq (n := w₁) (s := (univ : Finset Z))
    (by rw [Finset.card_univ]; exact hw₁)
  have hZpos : (0 : ℝ) < Fintype.card Z := by exact_mod_cast lt_of_lt_of_le hw₁pos hw₁
  -- the number of places of `D` whose value lies in `A k`
  have hdep : ∀ k, ∀ σ σ' : Z ≃ Z, (∀ u ∈ D, σ u = σ' u) →
      ((D.filter (fun u => σ u ∈ A k)).card : ℝ) = (D.filter (fun u => σ' u ∈ A k)).card := by
    intro k σ σ' h
    congr 2
    exact Finset.filter_congr (fun u hu => by rw [h u hu])
  have hlip : ∀ k, ∀ σ ∈ coloredBij (fun _ : Z => ()) (fun _ : Z => ()), ∀ v w,
      (fun _ : Z => ()) v = (fun _ : Z => ()) w →
      ((D.filter (fun u => (σ.trans (Equiv.swap v w)) u ∈ A k)).card : ℝ) -
        (D.filter (fun u => σ u ∈ A k)).card ≤ 1 := by
    intro k σ _ v w _
    have hsub : ∃ u₀ : Z, D.filter (fun u => (σ.trans (Equiv.swap v w)) u ∈ A k) ⊆
        insert u₀ (D.filter (fun u => σ u ∈ A k)) := by
      by_cases hv : v ∈ A k
      · by_cases hw : w ∈ A k
        · refine ⟨σ.symm v, fun u hu => ?_⟩
          rw [Finset.mem_filter, Equiv.trans_apply] at hu
          refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hu.1, ?_⟩)
          by_cases h1 : σ u = v
          · rw [h1]
            exact hv
          · by_cases h2 : σ u = w
            · rw [h2]
              exact hw
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at hu
              exact hu.2
        · refine ⟨σ.symm w, fun u hu => ?_⟩
          rw [Finset.mem_filter, Equiv.trans_apply] at hu
          by_cases h2 : σ u = w
          · refine Finset.mem_insert.2 (Or.inl ?_)
            rw [← h2, Equiv.symm_apply_apply]
          · refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hu.1, ?_⟩)
            by_cases h1 : σ u = v
            · rw [h1]
              exact hv
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at hu
              exact hu.2
      · refine ⟨σ.symm v, fun u hu => ?_⟩
        rw [Finset.mem_filter, Equiv.trans_apply] at hu
        by_cases h1 : σ u = v
        · refine Finset.mem_insert.2 (Or.inl ?_)
          rw [← h1, Equiv.symm_apply_apply]
        · refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hu.1, ?_⟩)
          by_cases h2 : σ u = w
          · rw [h2, Equiv.swap_apply_right] at hu
            exact absurd hu.2 hv
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at hu
            exact hu.2
    obtain ⟨u₀, hsub⟩ := hsub
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have h2 : ((D.filter (fun u => (σ.trans (Equiv.swap v w)) u ∈ A k)).card : ℝ) ≤
        (D.filter (fun u => σ u ∈ A k)).card + 1 := by exact_mod_cast h1
    linarith
  -- the mean
  have hmean : ∀ k, favg (coloredBij (fun _ : Z => ()) (fun _ : Z => ()))
      (fun σ => ((D.filter (fun u => σ u ∈ A k)).card : ℝ)) ≤ α * w₁ := by
    intro k
    have h1 : ∑ σ ∈ coloredBij (fun _ : Z => ()) (fun _ : Z => ()),
        ((D.filter (fun u => σ u ∈ A k)).card : ℝ) =
        ∑ u ∈ D, (((coloredBij (fun _ : Z => ()) (fun _ : Z => ())).filter
          (fun σ => σ u ∈ A k)).card : ℝ) := by
      have h5 : ∀ σ : Z ≃ Z, ((D.filter (fun u => σ u ∈ A k)).card : ℝ) =
          ∑ u ∈ D, if σ u ∈ A k then (1 : ℝ) else 0 := fun σ => by rw [Finset.sum_boole]
      simp only [h5]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_boole]
    have h3 : ∀ u ∈ D, (((coloredBij (fun _ : Z => ()) (fun _ : Z => ())).filter
        (fun σ => σ u ∈ A k)).card : ℝ) ≤
        α * (coloredBij (fun _ : Z => ()) (fun _ : Z => ())).card := by
      intro u _
      have h2 : (((coloredBij (fun _ : Z => ()) (fun _ : Z => ())).filter
          (fun σ => σ u ∈ A k)).card : ℝ) * Fintype.card Z =
          (A k).card * (coloredBij (fun _ : Z => ()) (fun _ : Z => ())).card := by
        exact_mod_cast card_filter_apply_mem_mul u (A k)
      have h4 : (((coloredBij (fun _ : Z => ()) (fun _ : Z => ())).filter
          (fun σ => σ u ∈ A k)).card : ℝ) * Fintype.card Z ≤
          α * (coloredBij (fun _ : Z => ()) (fun _ : Z => ())).card * Fintype.card Z := by
        rw [h2]
        nlinarith [mul_le_mul_of_nonneg_right (hA k) hSpos.le]
      exact le_of_mul_le_mul_right h4 hZpos
    rw [favg, h1, div_le_iff₀ hSpos]
    calc ∑ u ∈ D, (((coloredBij (fun _ : Z => ()) (fun _ : Z => ())).filter
          (fun σ => σ u ∈ A k)).card : ℝ)
        ≤ ∑ _u ∈ D, α * (coloredBij (fun _ : Z => ()) (fun _ : Z => ())).card :=
          Finset.sum_le_sum h3
      _ = α * w₁ * (coloredBij (fun _ : Z => ()) (fun _ : Z => ())).card := by
          rw [Finset.sum_const, hD, nsmul_eq_mul]
          ring
  -- the tail
  have hw₁pos' : (0 : ℝ) < w₁ := by exact_mod_cast hw₁pos
  have htail : ∀ k, (((coloredBij (fun _ : Z => ()) (fun _ : Z => ())).filter (fun σ =>
      favg (coloredBij (fun _ : Z => ()) (fun _ : Z => ()))
        (fun σ => ((D.filter (fun u => σ u ∈ A k)).card : ℝ)) + t ≤
        ((D.filter (fun u => σ u ∈ A k)).card : ℝ))).card : ℝ) ≤
      Real.exp (-2 * t ^ 2 / w₁) * (coloredBij (fun _ : Z => ()) (fun _ : Z => ())).card := by
    intro k
    have h := card_ge_le_of_swap_lipschitz (fun _ : Z => ()) (fun _ : Z => ())
      (fun σ => ((D.filter (fun u => σ u ∈ A k)).card : ℝ)) D 1 t (hdep k) (hlip k) ht
      (by rw [hD]; simpa using hw₁pos')
    rw [hD, one_pow, mul_one] at h
    exact h
  -- some bijection is good for all `k`
  by_contra hcon
  push Not at hcon
  have hcover : coloredBij (fun _ : Z => ()) (fun _ : Z => ()) ⊆
      univ.biUnion (fun k => (coloredBij (fun _ : Z => ()) (fun _ : Z => ())).filter (fun σ =>
        favg (coloredBij (fun _ : Z => ()) (fun _ : Z => ()))
          (fun σ => ((D.filter (fun u => σ u ∈ A k)).card : ℝ)) + t ≤
          ((D.filter (fun u => σ u ∈ A k)).card : ℝ))) := by
    intro σ hσ
    obtain ⟨k, hk⟩ := hcon (D.image σ)
      (by rw [Finset.card_image_of_injective _ σ.injective, hD])
    refine Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_filter.2 ⟨hσ, ?_⟩⟩
    have hF : (A k ∩ D.image σ).card = (D.filter (fun u => σ u ∈ A k)).card := by
      rw [← Finset.card_image_of_injective (D.filter (fun u => σ u ∈ A k)) σ.injective]
      congr 1
      ext z
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨hz, u, hu, rfl⟩
        exact ⟨u, ⟨hu, hz⟩, rfl⟩
      · rintro ⟨u, ⟨hu, hz⟩, rfl⟩
        exact ⟨hz, u, hu, rfl⟩
    rw [hF] at hk
    linarith [hmean k]
  have h1 := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have h2 : ((coloredBij (fun _ : Z => ()) (fun _ : Z => ())).card : ℝ) ≤
      ∑ k : κ, (((coloredBij (fun _ : Z => ()) (fun _ : Z => ())).filter (fun σ =>
        favg (coloredBij (fun _ : Z => ()) (fun _ : Z => ()))
          (fun σ => ((D.filter (fun u => σ u ∈ A k)).card : ℝ)) + t ≤
          ((D.filter (fun u => σ u ∈ A k)).card : ℝ))).card : ℝ) := by
    exact_mod_cast h1
  have h3 : ∑ k : κ, (((coloredBij (fun _ : Z => ()) (fun _ : Z => ())).filter (fun σ =>
        favg (coloredBij (fun _ : Z => ()) (fun _ : Z => ()))
          (fun σ => ((D.filter (fun u => σ u ∈ A k)).card : ℝ)) + t ≤
          ((D.filter (fun u => σ u ∈ A k)).card : ℝ))).card : ℝ) ≤
      Fintype.card κ * (Real.exp (-2 * t ^ 2 / w₁) *
        (coloredBij (fun _ : Z => ()) (fun _ : Z => ())).card) := by
    calc _ ≤ ∑ _k : κ, Real.exp (-2 * t ^ 2 / w₁) *
          (coloredBij (fun _ : Z => ()) (fun _ : Z => ())).card :=
          Finset.sum_le_sum fun k _ => htail k
      _ = Fintype.card κ * (Real.exp (-2 * t ^ 2 / w₁) *
          (coloredBij (fun _ : Z => ()) (fun _ : Z => ())).card) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  nlinarith [mul_pos (sub_pos.2 hsum) hSpos]

end Subsets

end Erdos1035Attempt

#print axioms Erdos1035Attempt.card_avoid_ge_of_lopsided
#print axioms Erdos1035Attempt.exists_avoid_of_lopsided
#print axioms Erdos1035Attempt.card_canon_mul_le
#print axioms Erdos1035Attempt.card_avoid_inter_canon_mul_le
#print axioms Erdos1035Attempt.exists_coloredBij_avoiding
#print axioms Erdos1035Attempt.sum_exp_le_of_swap_lipschitz
#print axioms Erdos1035Attempt.card_ge_le_of_swap_lipschitz
#print axioms Erdos1035Attempt.card_le_le_of_swap_lipschitz
#print axioms Erdos1035Attempt.card_canon_pairsOn_eq
#print axioms Erdos1035Attempt.card_filter_evalAt_mul
#print axioms Erdos1035Attempt.update_mem_validTuples_iff
#print axioms Erdos1035Attempt.exists_coloredBij_avoiding_families
#print axioms Erdos1035Attempt.exists_coloredBij_avoiding_events
#print axioms Erdos1035Attempt.exists_finset_card_inter_lt
