import FormalConjectures.ErdosProblems.«1035»

/-!
# Perfect matchings: the switching lemma and the pool bound

**This file does not prove Erdős 1035 or Theorem R.** It proves ingredients of Step 3 of the
human-style proof of Theorem R (`POLYNOMIAL_BOUND.md`): Lemma S and the pool bound in the proof
of Claim 3.

Let `A` be a bipartite graph between `U` and `X` (two finite types) in which every vertex has
degree at least `d`. A perfect matching is a bijection `σ : U ≃ X` with `A u (σ u)` for all `u`.
The set `matchings A M` holds the perfect matchings that contain all pairs of `M`.

## Main results

* `card_matchings_through_edge_mul_le`: the counting core of Lemma S. The perfect matchings
  through a fixed edge `u₀ x₀`, times `2 * d - |U| - 1`, are at most as many as the perfect
  matchings that avoid the edge.
* `card_matchings_insert_mul_le`: Lemma S with fixed pairs. Among the perfect matchings that
  contain `M`, those that contain one more pair have proportion at most
  `1 / (2 * d - |U| - |M|)`.
* `card_matchings_preimage_mul_le`: the chain rule. The perfect matchings that map a vertex of
  `Q` to every element of a set `J` have proportion at most `(|Q| / (2 * d - |U| - |J|)) ^ |J|`.
* `card_matchings_many_in_image_le`: the pool bound. If the minimum degree is at least
  `3 |U| / 4`, `|B| ≤ β |U|` and `8.2 β |Q| ≤ z ≤ |U| / 50`, then at least `z` vertices of `B`
  lie in `σ(Q)` for at most the proportion `2 ^ (-⌊z / 2⌋)` of the perfect matchings.
* `matchings_nonempty`: a perfect matching exists when the two sides have the same size and
  the minimum degree is at least half of it (Hall's theorem).
* `exists_matching_avoiding_pools`: if the bounds `2 ^ (-⌊z k / 2⌋)` of a finite family of
  pairs `(Q k, B k)` add up to less than `1`, some perfect matching puts fewer than `z k`
  vertices of `B k` into `σ(Q k)` for every `k`.

The choice of the family for the pools of Claim 3 is not formalized.
-/

namespace Erdos1035Attempt

open Finset

/-- **Lemma S (switching), counting form.** In a bipartite graph with minimum degree `d` on
both sides, every perfect matching through the edge `u₀ x₀` can be switched in at least
`2 * d - |U| - 1` ways into a perfect matching that avoids the edge, and different switches
give different matchings. -/
theorem card_matchings_through_edge_mul_le {U X : Type*} [Fintype U] [Fintype X]
    [DecidableEq U] [DecidableEq X] (A : U → X → Prop) [DecidableRel A] (d : ℕ)
    (hU : ∀ u, d ≤ (univ.filter (fun x => A u x)).card)
    (hX : ∀ x, d ≤ (univ.filter (fun u => A u x)).card)
    (u₀ : U) (x₀ : X) :
    ((univ : Finset (U ≃ X)).filter (fun σ => (∀ u, A u (σ u)) ∧ σ u₀ = x₀)).card
        * (2 * d - Fintype.card U - 1) ≤
      ((univ : Finset (U ≃ X)).filter (fun σ => (∀ u, A u (σ u)) ∧ σ u₀ ≠ x₀)).card := by
  obtain ⟨P₀, hP₀⟩ : ∃ P₀, P₀ =
      (univ : Finset (U ≃ X)).filter (fun σ => (∀ u, A u (σ u)) ∧ σ u₀ = x₀) := ⟨_, rfl⟩
  obtain ⟨P₁, hP₁⟩ : ∃ P₁, P₁ =
      (univ : Finset (U ≃ X)).filter (fun σ => (∀ u, A u (σ u)) ∧ σ u₀ ≠ x₀) := ⟨_, rfl⟩
  rw [← hP₀, ← hP₁]
  have hmem₀ : ∀ σ, σ ∈ P₀ ↔ (∀ u, A u (σ u)) ∧ σ u₀ = x₀ := by
    intro σ; rw [hP₀, Finset.mem_filter]; simp
  have hmem₁ : ∀ σ, σ ∈ P₁ ↔ (∀ u, A u (σ u)) ∧ σ u₀ ≠ x₀ := by
    intro σ; rw [hP₁, Finset.mem_filter]; simp
  -- the good switches of a matching `σ`
  obtain ⟨G, hGdef⟩ : ∃ G : (U ≃ X) → Finset U, ∀ σ u', u' ∈ G σ ↔
      u' ≠ u₀ ∧ A u' x₀ ∧ A u₀ (σ u') :=
    ⟨fun σ => univ.filter (fun u' => u' ≠ u₀ ∧ A u' x₀ ∧ A u₀ (σ u')), fun σ u' => by simp⟩
  -- every matching has many good switches
  have hG : ∀ σ ∈ P₀, 2 * d - Fintype.card U - 1 ≤ (G σ).card := by
    intro σ _
    obtain ⟨S₁, hS₁⟩ : ∃ S₁ : Finset U, ∀ u', u' ∈ S₁ ↔ A u' x₀ :=
      ⟨univ.filter (fun u' => A u' x₀), fun u' => by simp⟩
    obtain ⟨S₂, hS₂⟩ : ∃ S₂ : Finset U, ∀ u', u' ∈ S₂ ↔ A u₀ (σ u') :=
      ⟨univ.filter (fun u' => A u₀ (σ u')), fun u' => by simp⟩
    have h1 : d ≤ S₁.card := by
      have : S₁ = univ.filter (fun u' => A u' x₀) := by
        ext u'; rw [hS₁]; simp
      rw [this]; exact hX x₀
    have h2 : d ≤ S₂.card := by
      have : S₂.card = (univ.filter (fun x => A u₀ x)).card := by
        apply Finset.card_bij (fun u' _ => σ u')
        · intro u' hu'
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, (hS₂ u').mp hu'⟩
        · intro a _ b _ hab
          exact σ.injective hab
        · intro x hx
          refine ⟨σ.symm x, ?_, by simp⟩
          rw [hS₂]
          simpa using (Finset.mem_filter.mp hx).2
      rw [this]; exact hU u₀
    have h3 : S₁.card + S₂.card ≤ Fintype.card U + (S₁ ∩ S₂).card := by
      have := Finset.card_union_add_card_inter S₁ S₂
      have h4 : (S₁ ∪ S₂).card ≤ Fintype.card U := Finset.card_le_univ _
      omega
    have h5 : (S₁ ∩ S₂).erase u₀ ⊆ G σ := by
      intro u' hu'
      rw [Finset.mem_erase, Finset.mem_inter, hS₁, hS₂] at hu'
      rw [hGdef]
      exact ⟨hu'.1, hu'.2.1, hu'.2.2⟩
    have h6 := Finset.card_le_card h5
    have h7 : (S₁ ∩ S₂).card - 1 ≤ ((S₁ ∩ S₂).erase u₀).card := Finset.pred_card_le_card_erase
    omega
  -- different switches give different matchings, and all of them avoid the edge
  have hinj : (P₀.sigma G).card ≤ P₁.card := by
    apply Finset.card_le_card_of_injOn (fun p => (Equiv.swap u₀ p.2).trans p.1)
    · rintro ⟨σ, u'⟩ hp
      rw [Finset.mem_coe, Finset.mem_sigma] at hp
      obtain ⟨hσ, hu'⟩ := hp
      rw [hmem₀] at hσ
      rw [hGdef] at hu'
      obtain ⟨hne, hA1, hA2⟩ := hu'
      change (Equiv.swap u₀ u').trans σ ∈ P₁
      rw [hmem₁]
      constructor
      · intro u
        rw [Equiv.trans_apply]
        by_cases h0 : u = u₀
        · rw [h0, Equiv.swap_apply_left]; exact hA2
        · by_cases h1 : u = u'
          · rw [h1, Equiv.swap_apply_right, hσ.2]; exact hA1
          · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]; exact hσ.1 u
      · rw [Equiv.trans_apply, Equiv.swap_apply_left]
        intro h
        exact hne (σ.injective (h.trans hσ.2.symm))
    · rintro ⟨σ₁, u₁⟩ h₁ ⟨σ₂, u₂⟩ h₂ heq
      rw [Finset.mem_coe, Finset.mem_sigma] at h₁ h₂
      have hσ₁ := (hmem₀ σ₁).mp h₁.1
      have hσ₂ := (hmem₀ σ₂).mp h₂.1
      change (Equiv.swap u₀ u₁).trans σ₁ = (Equiv.swap u₀ u₂).trans σ₂ at heq
      have hu : u₁ = u₂ := by
        have e1 : ((Equiv.swap u₀ u₁).trans σ₁) u₁ = x₀ := by
          rw [Equiv.trans_apply, Equiv.swap_apply_right]; exact hσ₁.2
        have e2 : ((Equiv.swap u₀ u₂).trans σ₂) u₂ = x₀ := by
          rw [Equiv.trans_apply, Equiv.swap_apply_right]; exact hσ₂.2
        rw [heq] at e1
        exact ((Equiv.swap u₀ u₂).trans σ₂).injective (e1.trans e2.symm)
      subst hu
      have hσ : σ₁ = σ₂ := by
        ext u
        have h := congrArg (fun τ : U ≃ X => τ (Equiv.swap u₀ u₁ u)) heq
        simpa [Equiv.trans_apply] using h
      subst hσ
      rfl
  calc P₀.card * (2 * d - Fintype.card U - 1)
      ≤ ∑ σ ∈ P₀, (G σ).card := by
        rw [← smul_eq_mul]
        exact Finset.card_nsmul_le_sum P₀ _ _ hG
    _ = (P₀.sigma G).card := (Finset.card_sigma P₀ G).symm
    _ ≤ P₁.card := hinj

/- ### Perfect matchings that contain given pairs -/

section Pools

variable {U X : Type*} [Fintype U] [Fintype X] [DecidableEq U] [DecidableEq X]

/-- The perfect matchings of `A` that contain all pairs of `M`. -/
def matchings (A : U → X → Prop) [DecidableRel A] (M : Finset (U × X)) : Finset (U ≃ X) :=
  univ.filter (fun σ => (∀ u, A u (σ u)) ∧ ∀ p ∈ M, σ p.1 = p.2)

theorem mem_matchings {A : U → X → Prop} [DecidableRel A] {M : Finset (U × X)}
    {σ : U ≃ X} : σ ∈ matchings A M ↔ (∀ u, A u (σ u)) ∧ ∀ p ∈ M, σ p.1 = p.2 := by
  simp [matchings]

/-- **Lemma S with fixed pairs.** Among the perfect matchings that contain the pairs of `M`, the
ones that also contain the pair `(u₀, x₀)` are few: their number times `2 d - |U| - |M|` is at
most the number of all of them. -/
theorem card_matchings_insert_mul_le (A : U → X → Prop) [DecidableRel A] (d : ℕ)
    (hU : ∀ u, d ≤ (univ.filter (fun x => A u x)).card)
    (hX : ∀ x, d ≤ (univ.filter (fun u => A u x)).card)
    (M : Finset (U × X)) (u₀ : U) (x₀ : X) (hu₀ : ∀ p ∈ M, p.1 ≠ u₀) :
    (matchings A (insert (u₀, x₀) M)).card * (2 * d - Fintype.card U - M.card) ≤
      (matchings A M).card := by
  have hP₀ : matchings A (insert (u₀, x₀) M) =
      (matchings A M).filter (fun σ => σ u₀ = x₀) := by
    ext σ
    rw [Finset.mem_filter, mem_matchings, mem_matchings, Finset.forall_mem_insert]
    tauto
  have hsum := Finset.card_filter_add_card_filter_not (s := matchings A M)
    (fun σ => σ u₀ = x₀)
  -- the good switches of a matching `σ`
  obtain ⟨G, hGdef⟩ : ∃ G : (U ≃ X) → Finset U, ∀ σ u', u' ∈ G σ ↔
      u' ≠ u₀ ∧ (∀ p ∈ M, p.1 ≠ u') ∧ A u' x₀ ∧ A u₀ (σ u') :=
    ⟨fun σ => univ.filter
      (fun u' => u' ≠ u₀ ∧ (∀ p ∈ M, p.1 ≠ u') ∧ A u' x₀ ∧ A u₀ (σ u')), fun σ u' => by simp⟩
  have hG : ∀ σ ∈ (matchings A M).filter (fun σ => σ u₀ = x₀),
      2 * d - Fintype.card U - 1 - M.card ≤ (G σ).card := by
    intro σ _
    obtain ⟨S₁, hS₁⟩ : ∃ S₁ : Finset U, ∀ u', u' ∈ S₁ ↔ A u' x₀ :=
      ⟨univ.filter (fun u' => A u' x₀), fun u' => by simp⟩
    obtain ⟨S₂, hS₂⟩ : ∃ S₂ : Finset U, ∀ u', u' ∈ S₂ ↔ A u₀ (σ u') :=
      ⟨univ.filter (fun u' => A u₀ (σ u')), fun u' => by simp⟩
    have h1 : d ≤ S₁.card := by
      have : S₁ = univ.filter (fun u' => A u' x₀) := by
        ext u'; rw [hS₁]; simp
      rw [this]; exact hX x₀
    have h2 : d ≤ S₂.card := by
      have : S₂.card = (univ.filter (fun x => A u₀ x)).card := by
        apply Finset.card_bij (fun u' _ => σ u')
        · intro u' hu'
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, (hS₂ u').mp hu'⟩
        · intro a _ b _ hab
          exact σ.injective hab
        · intro x hx
          refine ⟨σ.symm x, ?_, by simp⟩
          rw [hS₂]
          simpa using (Finset.mem_filter.mp hx).2
      rw [this]; exact hU u₀
    have h3 : S₁.card + S₂.card ≤ Fintype.card U + (S₁ ∩ S₂).card := by
      have := Finset.card_union_add_card_inter S₁ S₂
      have h4 : (S₁ ∪ S₂).card ≤ Fintype.card U := Finset.card_le_univ _
      omega
    have h5 : (S₁ ∩ S₂).erase u₀ \ M.image Prod.fst ⊆ G σ := by
      intro u' hu'
      rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_inter, hS₁, hS₂] at hu'
      rw [hGdef]
      exact ⟨hu'.1.1, fun p hp h => hu'.2 (Finset.mem_image.2 ⟨p, hp, h⟩), hu'.1.2.1,
        hu'.1.2.2⟩
    have h6 := Finset.card_le_card h5
    have h7 : (S₁ ∩ S₂).card - 1 ≤ ((S₁ ∩ S₂).erase u₀).card :=
      Finset.pred_card_le_card_erase
    have h8 := Finset.le_card_sdiff (M.image Prod.fst) ((S₁ ∩ S₂).erase u₀)
    have h9 : (M.image Prod.fst).card ≤ M.card := Finset.card_image_le
    omega
  -- different switches give different matchings, and all of them avoid the pair
  have hinj : (((matchings A M).filter (fun σ => σ u₀ = x₀)).sigma G).card ≤
      ((matchings A M).filter (fun σ => ¬ σ u₀ = x₀)).card := by
    apply Finset.card_le_card_of_injOn (fun p => (Equiv.swap u₀ p.2).trans p.1)
    · rintro ⟨σ, u'⟩ hp
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, mem_matchings] at hp
      obtain ⟨⟨⟨hσA, hσM⟩, hσ0⟩, hu'⟩ := hp
      rw [hGdef] at hu'
      obtain ⟨hne, hMu', hA1, hA2⟩ := hu'
      change (Equiv.swap u₀ u').trans σ ∈ _
      rw [Finset.mem_coe, Finset.mem_filter, mem_matchings]
      refine ⟨⟨fun u => ?_, fun p hp => ?_⟩, ?_⟩
      · rw [Equiv.trans_apply]
        by_cases h0 : u = u₀
        · rw [h0, Equiv.swap_apply_left]; exact hA2
        · by_cases h1 : u = u'
          · rw [h1, Equiv.swap_apply_right, hσ0]; exact hA1
          · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]; exact hσA u
      · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (hu₀ p hp) (hMu' p hp)]
        exact hσM p hp
      · rw [Equiv.trans_apply, Equiv.swap_apply_left]
        intro h
        exact hne (σ.injective (h.trans hσ0.symm))
    · rintro ⟨σ₁, u₁⟩ h₁ ⟨σ₂, u₂⟩ h₂ heq
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at h₁ h₂
      change (Equiv.swap u₀ u₁).trans σ₁ = (Equiv.swap u₀ u₂).trans σ₂ at heq
      have hu : u₁ = u₂ := by
        have e1 : ((Equiv.swap u₀ u₁).trans σ₁) u₁ = x₀ := by
          rw [Equiv.trans_apply, Equiv.swap_apply_right]; exact h₁.1.2
        have e2 : ((Equiv.swap u₀ u₂).trans σ₂) u₂ = x₀ := by
          rw [Equiv.trans_apply, Equiv.swap_apply_right]; exact h₂.1.2
        rw [heq] at e1
        exact ((Equiv.swap u₀ u₂).trans σ₂).injective (e1.trans e2.symm)
      subst hu
      have hσ : σ₁ = σ₂ := by
        ext u
        have h := congrArg (fun τ : U ≃ X => τ (Equiv.swap u₀ u₁ u)) heq
        simpa [Equiv.trans_apply] using h
      subst hσ
      rfl
  have hmain : ((matchings A M).filter (fun σ => σ u₀ = x₀)).card *
      (2 * d - Fintype.card U - 1 - M.card) ≤
      ((matchings A M).filter (fun σ => ¬ σ u₀ = x₀)).card := by
    calc ((matchings A M).filter (fun σ => σ u₀ = x₀)).card *
          (2 * d - Fintype.card U - 1 - M.card)
        ≤ ∑ σ ∈ (matchings A M).filter (fun σ => σ u₀ = x₀), (G σ).card := by
          rw [← smul_eq_mul]
          exact Finset.card_nsmul_le_sum _ _ _ hG
      _ = (((matchings A M).filter (fun σ => σ u₀ = x₀)).sigma G).card :=
          (Finset.card_sigma _ G).symm
      _ ≤ ((matchings A M).filter (fun σ => ¬ σ u₀ = x₀)).card := hinj
  rw [hP₀]
  rcases Nat.eq_zero_or_pos (2 * d - Fintype.card U - M.card) with h0 | hpos
  · rw [h0, Nat.mul_zero]
    exact Nat.zero_le _
  · have hc : 2 * d - Fintype.card U - M.card =
        (2 * d - Fintype.card U - 1 - M.card) + 1 := by omega
    rw [hc, Nat.mul_succ]
    linarith

/-- **The chain rule.** Let no pair of `M` have its second coordinate in `J`. Among the perfect
matchings that contain `M`, the ones that map a vertex of `Q` to every element of `J` have
proportion at most `(|Q| / (2 d - |U| - |M| - |J|)) ^ |J|`. -/
theorem card_matchings_preimage_mul_le (A : U → X → Prop) [DecidableRel A] (d : ℕ)
    (hU : ∀ u, d ≤ (univ.filter (fun x => A u x)).card)
    (hX : ∀ x, d ≤ (univ.filter (fun u => A u x)).card) (Q : Finset U) (J : Finset X) :
    ∀ M : Finset (U × X), (∀ p ∈ M, p.2 ∉ J) →
      ((matchings A M).filter (fun σ => ∀ x ∈ J, σ.symm x ∈ Q)).card *
          (2 * d - Fintype.card U - M.card - J.card) ^ J.card ≤
        Q.card ^ J.card * (matchings A M).card := by
  induction J using Finset.induction_on with
  | empty =>
    intro M _
    simp
  | insert x₁ J' hx₁ ih =>
    intro M hM
    rw [Finset.card_insert_of_notMem hx₁]
    have hcover : (matchings A M).filter (fun σ => ∀ x ∈ insert x₁ J', σ.symm x ∈ Q) ⊆
        Q.biUnion (fun u => (matchings A (insert (u, x₁) M)).filter
          (fun σ => ∀ x ∈ J', σ.symm x ∈ Q)) := by
      intro σ hσ
      rw [Finset.mem_filter, mem_matchings] at hσ
      refine Finset.mem_biUnion.2 ⟨σ.symm x₁, hσ.2 x₁ (Finset.mem_insert_self _ _), ?_⟩
      rw [Finset.mem_filter, mem_matchings, Finset.forall_mem_insert]
      exact ⟨⟨hσ.1.1, by simp, hσ.1.2⟩, fun x hx => hσ.2 x (Finset.mem_insert_of_mem hx)⟩
    have hpiece : ∀ u ∈ Q, ((matchings A (insert (u, x₁) M)).filter
        (fun σ => ∀ x ∈ J', σ.symm x ∈ Q)).card *
        (2 * d - Fintype.card U - M.card - (J'.card + 1)) ^ (J'.card + 1) ≤
        Q.card ^ J'.card * (matchings A M).card := by
      intro u _
      by_cases hu : ∀ p ∈ M, p.1 ≠ u
      · have hM' : ∀ p ∈ insert (u, x₁) M, p.2 ∉ J' := by
          intro p hp
          rcases Finset.mem_insert.1 hp with rfl | hp'
          · exact hx₁
          · exact fun h => hM p hp' (Finset.mem_insert_of_mem h)
        have hnot : (u, x₁) ∉ M := fun h => hu (u, x₁) h rfl
        have IH := ih (insert (u, x₁) M) hM'
        rw [Finset.card_insert_of_notMem hnot] at IH
        have hc' : 2 * d - Fintype.card U - (M.card + 1) - J'.card =
            2 * d - Fintype.card U - M.card - (J'.card + 1) := by omega
        rw [hc'] at IH
        have hsw := card_matchings_insert_mul_le A d hU hX M u x₁ hu
        have hcle : 2 * d - Fintype.card U - M.card - (J'.card + 1) ≤
            2 * d - Fintype.card U - M.card := by omega
        calc ((matchings A (insert (u, x₁) M)).filter
              (fun σ => ∀ x ∈ J', σ.symm x ∈ Q)).card *
              (2 * d - Fintype.card U - M.card - (J'.card + 1)) ^ (J'.card + 1)
            = ((matchings A (insert (u, x₁) M)).filter
                (fun σ => ∀ x ∈ J', σ.symm x ∈ Q)).card *
                (2 * d - Fintype.card U - M.card - (J'.card + 1)) ^ J'.card *
                (2 * d - Fintype.card U - M.card - (J'.card + 1)) := by
              rw [pow_succ]
              ring
          _ ≤ Q.card ^ J'.card * (matchings A (insert (u, x₁) M)).card *
                (2 * d - Fintype.card U - M.card - (J'.card + 1)) :=
              Nat.mul_le_mul_right _ IH
          _ ≤ Q.card ^ J'.card * (matchings A (insert (u, x₁) M)).card *
                (2 * d - Fintype.card U - M.card) := Nat.mul_le_mul_left _ hcle
          _ = Q.card ^ J'.card * ((matchings A (insert (u, x₁) M)).card *
                (2 * d - Fintype.card U - M.card)) := by ring
          _ ≤ Q.card ^ J'.card * (matchings A M).card := Nat.mul_le_mul_left _ hsw
      · push Not at hu
        obtain ⟨p, hp, hpu⟩ := hu
        have hempty : matchings A (insert (u, x₁) M) = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun σ hσ => ?_
          rw [mem_matchings, Finset.forall_mem_insert] at hσ
          have h1 : σ p.1 = p.2 := hσ.2.2 p hp
          have h2 : σ u = x₁ := hσ.2.1
          rw [hpu, h2] at h1
          exact hM p hp (by rw [← h1]; exact Finset.mem_insert_self x₁ J')
        rw [hempty]
        simp
    calc ((matchings A M).filter (fun σ => ∀ x ∈ insert x₁ J', σ.symm x ∈ Q)).card *
          (2 * d - Fintype.card U - M.card - (J'.card + 1)) ^ (J'.card + 1)
        ≤ (∑ u ∈ Q, ((matchings A (insert (u, x₁) M)).filter
            (fun σ => ∀ x ∈ J', σ.symm x ∈ Q)).card) *
            (2 * d - Fintype.card U - M.card - (J'.card + 1)) ^ (J'.card + 1) :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hcover).trans Finset.card_biUnion_le)
      _ = ∑ u ∈ Q, ((matchings A (insert (u, x₁) M)).filter
            (fun σ => ∀ x ∈ J', σ.symm x ∈ Q)).card *
            (2 * d - Fintype.card U - M.card - (J'.card + 1)) ^ (J'.card + 1) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _u ∈ Q, Q.card ^ J'.card * (matchings A M).card := Finset.sum_le_sum hpiece
      _ = Q.card ^ (J'.card + 1) * (matchings A M).card := by
          rw [Finset.sum_const, smul_eq_mul, pow_succ]
          ring

/-- **The pool bound, counting form.** For a set `Q` of places and a set `B` of vertices, the
perfect matchings `σ` for which at least `z` vertices of `B` lie in `σ(Q)` satisfy
`count * C(z, j) * (2 d - |U| - j) ^ j ≤ C(|B|, j) * |Q| ^ j * (number of perfect matchings)`. -/
theorem card_matchings_many_in_image_mul_le (A : U → X → Prop) [DecidableRel A] (d : ℕ)
    (hU : ∀ u, d ≤ (univ.filter (fun x => A u x)).card)
    (hX : ∀ x, d ≤ (univ.filter (fun u => A u x)).card) (Q : Finset U) (B : Finset X)
    (z j : ℕ) :
    ((matchings A ∅).filter (fun σ : U ≃ X => z ≤ (B ∩ Q.image σ).card)).card * z.choose j *
        (2 * d - Fintype.card U - j) ^ j ≤
      (B.card).choose j * Q.card ^ j * (matchings A ∅).card := by
  have hdc : ∑ σ ∈ matchings A ∅, ((B ∩ Q.image σ).card).choose j =
      ∑ J ∈ powersetCard j B,
        ((matchings A ∅).filter (fun σ => ∀ x ∈ J, σ.symm x ∈ Q)).card := by
    have h1 : ∀ σ ∈ matchings A ∅, ((B ∩ Q.image σ).card).choose j =
        ((powersetCard j B).filter (fun J => ∀ x ∈ J, σ.symm x ∈ Q)).card := by
      intro σ _
      rw [← Finset.card_powersetCard]
      congr 1
      ext J
      rw [Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_inter_iff]
      constructor
      · rintro ⟨⟨hJB, hJQ⟩, hJc⟩
        refine ⟨⟨hJB, hJc⟩, fun x hx => ?_⟩
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (hJQ hx)
        simpa using hu
      · rintro ⟨⟨hJB, hJc⟩, hJQ⟩
        exact ⟨⟨hJB, fun x hx => Finset.mem_image.2 ⟨σ.symm x, hJQ x hx, by simp⟩⟩, hJc⟩
    rw [Finset.sum_congr rfl h1]
    exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (σ : U ≃ X) (J : Finset X) => ∀ x ∈ J, σ.symm x ∈ Q)
  have hJ : ∀ J ∈ powersetCard j B,
      ((matchings A ∅).filter (fun σ => ∀ x ∈ J, σ.symm x ∈ Q)).card *
        (2 * d - Fintype.card U - j) ^ j ≤ Q.card ^ j * (matchings A ∅).card := by
    intro J hJ
    have hJc := (Finset.mem_powersetCard.1 hJ).2
    have h2 := card_matchings_preimage_mul_le A d hU hX Q J ∅ (by simp)
    rw [Finset.card_empty, Nat.sub_zero, hJc] at h2
    exact h2
  have hsum : (∑ σ ∈ matchings A ∅, ((B ∩ Q.image σ).card).choose j) *
      (2 * d - Fintype.card U - j) ^ j ≤
      (B.card).choose j * (Q.card ^ j * (matchings A ∅).card) := by
    rw [hdc, Finset.sum_mul]
    calc ∑ J ∈ powersetCard j B,
          ((matchings A ∅).filter (fun σ => ∀ x ∈ J, σ.symm x ∈ Q)).card *
            (2 * d - Fintype.card U - j) ^ j
        ≤ ∑ _J ∈ powersetCard j B, Q.card ^ j * (matchings A ∅).card :=
          Finset.sum_le_sum hJ
      _ = (B.card).choose j * (Q.card ^ j * (matchings A ∅).card) := by
          rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
  have htail : ((matchings A ∅).filter (fun σ : U ≃ X => z ≤ (B ∩ Q.image σ).card)).card *
      z.choose j ≤ ∑ σ ∈ matchings A ∅, ((B ∩ Q.image σ).card).choose j := by
    calc ((matchings A ∅).filter (fun σ : U ≃ X => z ≤ (B ∩ Q.image σ).card)).card * z.choose j
        = ∑ _σ ∈ (matchings A ∅).filter (fun σ : U ≃ X => z ≤ (B ∩ Q.image σ).card),
            z.choose j := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ σ ∈ (matchings A ∅).filter (fun σ : U ≃ X => z ≤ (B ∩ Q.image σ).card),
            ((B ∩ Q.image σ).card).choose j :=
          Finset.sum_le_sum fun σ hσ => Nat.choose_le_choose j (Finset.mem_filter.1 hσ).2
      _ ≤ ∑ σ ∈ matchings A ∅, ((B ∩ Q.image σ).card).choose j :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  calc ((matchings A ∅).filter (fun σ : U ≃ X => z ≤ (B ∩ Q.image σ).card)).card * z.choose j *
        (2 * d - Fintype.card U - j) ^ j
      ≤ (∑ σ ∈ matchings A ∅, ((B ∩ Q.image σ).card).choose j) *
          (2 * d - Fintype.card U - j) ^ j := Nat.mul_le_mul_right _ htail
    _ ≤ (B.card).choose j * (Q.card ^ j * (matchings A ∅).card) := hsum
    _ = (B.card).choose j * Q.card ^ j * (matchings A ∅).card := by ring

/-- **The pool bound.** Let every vertex of the bipartite graph have degree at least three
quarters of `|U|`. Let `B` have at most `β |U|` vertices and let `8.2 β |Q| ≤ z ≤ |U| / 50`.
Then at least `z` vertices of `B` lie in `σ(Q)` for at most the proportion `2 ^ (-⌊z / 2⌋)` of
the perfect matchings `σ`. -/
theorem card_matchings_many_in_image_le (A : U → X → Prop) [DecidableRel A] (d : ℕ)
    (hU : ∀ u, d ≤ (univ.filter (fun x => A u x)).card)
    (hX : ∀ x, d ≤ (univ.filter (fun u => A u x)).card) (Q : Finset U) (B : Finset X)
    (z : ℕ) (β : ℝ) (hd : 3 * Fintype.card U ≤ 4 * d)
    (hB : (B.card : ℝ) ≤ β * Fintype.card U) (hz1 : 8.2 * β * Q.card ≤ z)
    (hz2 : 50 * z ≤ Fintype.card U) :
    ((matchings A ∅).filter (fun σ : U ≃ X => z ≤ (B ∩ Q.image σ).card)).card *
        2 ^ (z / 2) ≤ (matchings A ∅).card := by
  by_cases hbz : B.card < z
  · have hempty : (matchings A ∅).filter
        (fun σ : U ≃ X => z ≤ (B ∩ Q.image σ).card) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun σ _ h => ?_
      have := Finset.card_le_card (Finset.inter_subset_left : B ∩ Q.image σ ⊆ B)
      omega
    rw [hempty]
    simp
  rw [not_lt] at hbz
  by_cases hqz : Q.card < z
  · have hempty : (matchings A ∅).filter
        (fun σ : U ≃ X => z ≤ (B ∩ Q.image σ).card) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun σ _ h => ?_
      have h1 := Finset.card_le_card (Finset.inter_subset_right : B ∩ Q.image σ ⊆ Q.image σ)
      have h2 : (Q.image σ).card ≤ Q.card := Finset.card_image_le
      omega
    rw [hempty]
    simp
  rw [not_lt] at hqz
  by_cases hz0 : z = 0
  · subst hz0
    simp
  have hzpos : 0 < z := Nat.pos_of_ne_zero hz0
  have h3 := card_matchings_many_in_image_mul_le A d hU hX Q B z (z / 2)
  have hjz : 2 * (z / 2) ≤ z := Nat.mul_div_le z 2
  have hjz' : (2 : ℝ) * ((z / 2 : ℕ) : ℝ) ≤ z := by exact_mod_cast hjz
  have hd' : (3 : ℝ) * Fintype.card U ≤ 4 * d := by exact_mod_cast hd
  have hz2' : (50 : ℝ) * z ≤ Fintype.card U := by exact_mod_cast hz2
  have hM0 : (0 : ℝ) ≤ Fintype.card U := Nat.cast_nonneg _
  have hz0' : (0 : ℝ) ≤ z := Nat.cast_nonneg _
  have hc : (Fintype.card U : ℝ) * 0.49 ≤ ((2 * d - Fintype.card U - z / 2 : ℕ) : ℝ) := by
    have h1 : Fintype.card U + z / 2 ≤ 2 * d := by omega
    rw [Nat.sub_sub, Nat.cast_sub h1]
    push_cast
    linarith
  have hzj : (z : ℝ) / 2 ≤ ((z + 1 - z / 2 : ℕ) : ℝ) := by
    have h1 : z / 2 ≤ z + 1 := by omega
    rw [Nat.cast_sub h1]
    push_cast
    linarith
  have hbpos : (0 : ℝ) < B.card := by exact_mod_cast lt_of_lt_of_le hzpos hbz
  have hspos : (0 : ℝ) < Q.card := by exact_mod_cast lt_of_lt_of_le hzpos hqz
  have hkey : 2 * ((B.card : ℝ) * Q.card) ≤
      ((z + 1 - z / 2 : ℕ) : ℝ) * ((2 * d - Fintype.card U - z / 2 : ℕ) : ℝ) := by
    have h1 : (B.card : ℝ) * Q.card ≤ β * Fintype.card U * Q.card :=
      mul_le_mul_of_nonneg_right hB hspos.le
    have h2 : β * Q.card ≤ z / 8.2 := by
      rw [le_div_iff₀ (by norm_num)]
      linarith
    have h4 : (z : ℝ) / 2 * (Fintype.card U * 0.49) ≤
        ((z + 1 - z / 2 : ℕ) : ℝ) * ((2 * d - Fintype.card U - z / 2 : ℕ) : ℝ) :=
      mul_le_mul hzj hc (by positivity) (le_trans (by positivity) hzj)
    have h5 := mul_le_mul_of_nonneg_left h2 hM0
    nlinarith [mul_nonneg hM0 hz0']
  have hch1 : ((B.card).choose (z / 2) : ℝ) ≤ (B.card : ℝ) ^ (z / 2) / (z / 2).factorial :=
    Nat.choose_le_pow_div (z / 2) B.card
  have hch2 : (((z + 1 - z / 2 : ℕ) : ℝ)) ^ (z / 2) / (z / 2).factorial ≤
      (z.choose (z / 2) : ℝ) := Nat.pow_le_choose (z / 2) z
  have hfact : (0 : ℝ) < (z / 2).factorial := by exact_mod_cast Nat.factorial_pos (z / 2)
  have hfne := hfact.ne'
  generalize hcount : ((matchings A ∅).filter
    (fun σ : U ≃ X => z ≤ (B ∩ Q.image σ).card)).card = count at h3 ⊢
  generalize (matchings A ∅).card = N at h3 ⊢
  generalize z / 2 = j at *
  generalize ((z + 1 - j : ℕ) : ℝ) = w at *
  have h3' : (count : ℝ) * (z.choose j : ℝ) * ((2 * d - Fintype.card U - j : ℕ) : ℝ) ^ j ≤
      ((B.card).choose j : ℝ) * (Q.card : ℝ) ^ j * N := by exact_mod_cast h3
  generalize ((2 * d - Fintype.card U - j : ℕ) : ℝ) = c at *
  have hcnt0 : (0 : ℝ) ≤ count := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hw0 : 0 ≤ w := le_trans (by positivity) hzj
  have hc0 : 0 ≤ c := le_trans (by positivity) hc
  have hstep1 : (count : ℝ) * (w ^ j / j.factorial) * c ^ j ≤
      (B.card : ℝ) ^ j / j.factorial * (Q.card : ℝ) ^ j * N := by
    calc (count : ℝ) * (w ^ j / j.factorial) * c ^ j
        ≤ count * (z.choose j : ℝ) * c ^ j := by gcongr
      _ ≤ ((B.card).choose j : ℝ) * (Q.card : ℝ) ^ j * N := h3'
      _ ≤ (B.card : ℝ) ^ j / j.factorial * (Q.card : ℝ) ^ j * N := by gcongr
  have hstep2 : (count : ℝ) * w ^ j * c ^ j ≤ (B.card : ℝ) ^ j * (Q.card : ℝ) ^ j * N := by
    have h6 := mul_le_mul_of_nonneg_right hstep1 hfact.le
    have e1 : (count : ℝ) * (w ^ j / j.factorial) * c ^ j * j.factorial =
        count * w ^ j * c ^ j := by field_simp
    have e2 : (B.card : ℝ) ^ j / j.factorial * (Q.card : ℝ) ^ j * N * j.factorial =
        (B.card : ℝ) ^ j * (Q.card : ℝ) ^ j * N := by field_simp
    linarith
  have hpow : (2 * ((B.card : ℝ) * Q.card)) ^ j ≤ (w * c) ^ j :=
    pow_le_pow_left₀ (by positivity) hkey j
  have hfinal : (count : ℝ) * 2 ^ j * ((B.card : ℝ) * Q.card) ^ j ≤
      N * ((B.card : ℝ) * Q.card) ^ j := by
    calc (count : ℝ) * 2 ^ j * ((B.card : ℝ) * Q.card) ^ j
        = count * (2 * ((B.card : ℝ) * Q.card)) ^ j := by
          rw [mul_pow]
          ring
      _ ≤ count * (w * c) ^ j := mul_le_mul_of_nonneg_left hpow hcnt0
      _ = count * w ^ j * c ^ j := by
          rw [mul_pow]
          ring
      _ ≤ (B.card : ℝ) ^ j * (Q.card : ℝ) ^ j * N := hstep2
      _ = N * ((B.card : ℝ) * Q.card) ^ j := by
          rw [mul_pow]
          ring
  have hbs : (0 : ℝ) < ((B.card : ℝ) * Q.card) ^ j := pow_pos (mul_pos hbpos hspos) j
  have hres := le_of_mul_le_mul_right hfinal hbs
  exact_mod_cast hres

/-- A bipartite graph between two sides of the same size in which every vertex has degree at
least half of the side has a perfect matching (Hall's theorem). -/
theorem matchings_nonempty (A : U → X → Prop) [DecidableRel A] (d : ℕ)
    (hU : ∀ u, d ≤ (univ.filter (fun x => A u x)).card)
    (hX : ∀ x, d ≤ (univ.filter (fun u => A u x)).card)
    (hcard : Fintype.card U = Fintype.card X) (hd : Fintype.card U ≤ 2 * d) :
    (matchings A ∅).Nonempty := by
  have hHall : ∃ f : U → X, Function.Injective f ∧
      ∀ u, f u ∈ univ.filter (fun x => A u x) := by
    rw [← Finset.all_card_le_biUnion_card_iff_exists_injective]
    intro S
    by_cases hS : S.card ≤ d
    · rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
      · simp
      · exact hS.trans ((hU u).trans (Finset.card_le_card
          (Finset.subset_biUnion_of_mem (fun u => univ.filter (fun x => A u x)) hu)))
    · rw [not_le] at hS
      have hall : S.biUnion (fun u => univ.filter (fun x => A u x)) = univ := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_contra hcon
        push Not at hcon
        have h1 : univ.filter (fun u => A u x) ⊆ univ \ S := by
          intro u hu
          rw [Finset.mem_filter] at hu
          rw [Finset.mem_sdiff]
          exact ⟨Finset.mem_univ _, fun huS => hcon u huS hu.2⟩
        have h2 := Finset.card_le_card h1
        have h3 := hX x
        have h4 := Finset.card_le_univ S
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ] at h2
        omega
      rw [hall, Finset.card_univ, ← hcard]
      exact Finset.card_le_univ S
  obtain ⟨f, hf, hfA⟩ := hHall
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩
  refine ⟨Equiv.ofBijective f hbij, ?_⟩
  rw [mem_matchings]
  exact ⟨fun u => by simpa using (Finset.mem_filter.1 (hfA u)).2, by simp⟩

/-- **Pools exist.** Let every vertex of the bipartite graph have degree at least three quarters
of the side. For a finite family of pairs `(Q k, B k)` with thresholds `z k` as in the pool
bound, if the bounds `2 ^ (-⌊z k / 2⌋)` add up to less than `1`, then some perfect matching `σ`
puts fewer than `z k` vertices of `B k` into `σ(Q k)`, for every `k`. -/
theorem exists_matching_avoiding_pools {κ : Type*} [Fintype κ] (A : U → X → Prop)
    [DecidableRel A] (d : ℕ)
    (hU : ∀ u, d ≤ (univ.filter (fun x => A u x)).card)
    (hX : ∀ x, d ≤ (univ.filter (fun u => A u x)).card)
    (hcard : Fintype.card U = Fintype.card X) (hd : 3 * Fintype.card U ≤ 4 * d)
    (Q : κ → Finset U) (B : κ → Finset X) (z : κ → ℕ) (β : κ → ℝ)
    (hB : ∀ k, ((B k).card : ℝ) ≤ β k * Fintype.card U)
    (hz1 : ∀ k, 8.2 * β k * (Q k).card ≤ z k) (hz2 : ∀ k, 50 * z k ≤ Fintype.card U)
    (hsum : ∑ k, (1 / 2 : ℝ) ^ (z k / 2) < 1) :
    ∃ σ : U ≃ X, (∀ u, A u (σ u)) ∧ ∀ k, (B k ∩ (Q k).image σ).card < z k := by
  have hne := matchings_nonempty A d hU hX hcard (by omega)
  have hNpos : (0 : ℝ) < (matchings A ∅).card := by exact_mod_cast hne.card_pos
  have hbad : ∀ k, (((matchings A ∅).filter
      (fun σ : U ≃ X => z k ≤ (B k ∩ (Q k).image σ).card)).card : ℝ) ≤
      (1 / 2 : ℝ) ^ (z k / 2) * (matchings A ∅).card := by
    intro k
    have h := card_matchings_many_in_image_le A d hU hX (Q k) (B k) (z k) (β k) hd (hB k)
      (hz1 k) (hz2 k)
    have h' : (((matchings A ∅).filter
        (fun σ : U ≃ X => z k ≤ (B k ∩ (Q k).image σ).card)).card : ℝ) * 2 ^ (z k / 2) ≤
        (matchings A ∅).card := by exact_mod_cast h
    rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact h'
  by_contra hcon
  push Not at hcon
  have hcover : matchings A ∅ ⊆ univ.biUnion (fun k => (matchings A ∅).filter
      (fun σ : U ≃ X => z k ≤ (B k ∩ (Q k).image σ).card)) := by
    intro σ hσ
    obtain ⟨k, hk⟩ := hcon σ (mem_matchings.1 hσ).1
    exact Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_filter.2 ⟨hσ, hk⟩⟩
  have h1 := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have h2 : ((matchings A ∅).card : ℝ) ≤ ∑ k, (((matchings A ∅).filter
      (fun σ : U ≃ X => z k ≤ (B k ∩ (Q k).image σ).card)).card : ℝ) := by
    exact_mod_cast h1
  have h3 : ∑ k, (((matchings A ∅).filter
      (fun σ : U ≃ X => z k ≤ (B k ∩ (Q k).image σ).card)).card : ℝ) ≤
      (∑ k, (1 / 2 : ℝ) ^ (z k / 2)) * (matchings A ∅).card := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => hbad k
  nlinarith [mul_pos (sub_pos.2 hsum) hNpos]

end Pools

end Erdos1035Attempt

#print axioms Erdos1035Attempt.card_matchings_through_edge_mul_le
#print axioms Erdos1035Attempt.card_matchings_insert_mul_le
#print axioms Erdos1035Attempt.card_matchings_preimage_mul_le
#print axioms Erdos1035Attempt.card_matchings_many_in_image_mul_le
#print axioms Erdos1035Attempt.card_matchings_many_in_image_le
#print axioms Erdos1035Attempt.matchings_nonempty
#print axioms Erdos1035Attempt.exists_matching_avoiding_pools
