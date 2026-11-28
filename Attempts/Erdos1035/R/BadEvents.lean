import E1035.Places

/-!
# Theorem R, Step 5: the bad event of a part

This is a part of the assembly of Theorem R (`POLYNOMIAL_BOUND.md`). It is not checked on its
own: it imports files of this folder that are compiled separately. See `README.md`.

For a set `Q` of cells, the region of `Q` consists of the places in these cells. A function that
counts the places of a region with a property of the labels of their closed neighbourhoods
depends only on the labels of the places in the cells near `Q`, and exchanging two labels changes
it by at most `2 (m + 1)`. So it is concentrated around its mean. This gives Claim 6: the bad
event of a part is rare.
-/

namespace Erdos1035Attempt

open Finset

section PlaceCounts

variable {m b : ℕ}

/-- The region of a set of cells: the places in these cells. -/
def region (hb : b ≤ m) (Q : Finset (Fin b → Bool)) : Finset (Fin m → Bool) :=
  univ.filter (fun w => cellOf hb w ∈ Q)

theorem mem_region {hb : b ≤ m} {Q : Finset (Fin b → Bool)} {w : Fin m → Bool} :
    w ∈ region hb Q ↔ cellOf hb w ∈ Q := by
  simp [region]

theorem card_region (hb : b ≤ m) (Q : Finset (Fin b → Bool)) :
    (region hb Q).card = Q.card * 2 ^ (m - b) := by
  have h : region hb Q = Q.biUnion (cellSet hb) := by
    ext w
    rw [mem_region, Finset.mem_biUnion]
    constructor
    · intro hw
      exact ⟨cellOf hb w, hw, mem_cellSet.2 rfl⟩
    · rintro ⟨q, hq, hw⟩
      rw [mem_cellSet.1 hw]
      exact hq
  have hdisj : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → Disjoint (cellSet hb q) (cellSet hb q') := by
    intro q _ q' _ hne
    rw [Finset.disjoint_left]
    intro w hw hw'
    exact hne ((mem_cellSet.1 hw).symm.trans (mem_cellSet.1 hw'))
  rw [h, Finset.card_biUnion hdisj, Finset.sum_congr rfl (fun q _ => card_cellSet hb q),
    Finset.sum_const, smul_eq_mul]

theorem card_region_nearCells_le (hb : b ≤ m) (Q : Finset (Fin b → Bool)) :
    (region hb (nearCells Q)).card ≤ (b + 1) * (region hb Q).card := by
  rw [card_region, card_region, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (card_nearCells_le Q)

/-- The place `a` lies in the closed neighbourhood of `w` exactly if `w` lies in the closed
neighbourhood of `a`. -/
theorem exists_nbhdTuple_eq_comm (w a : Fin m → Bool) :
    (∃ j, nbhdTuple w j = a) ↔ ∃ j, nbhdTuple a j = w := by
  rw [exists_nbhdTuple_eq_iff, exists_nbhdTuple_eq_iff]
  have h : univ.filter (fun i => w i ≠ a i) = univ.filter (fun i => a i ≠ w i) :=
    Finset.filter_congr fun i _ => ne_comm
  rw [h]

open scoped Classical in
/-- The number of the places `w` of `R` for which the labels of the closed neighbourhood of `w`
have the property `p w`. -/
noncomputable def countPlaces (R : Finset (Fin m → Bool))
    (p : (Fin m → Bool) → (Fin (m + 1) → Fin (2 ^ m)) → Prop)
    (σ : (Fin m → Bool) ≃ Fin (2 ^ m)) : ℕ :=
  (R.filter (fun w => p w (fun j => σ (nbhdTuple w j)))).card

open scoped Classical in
/-- Exchanging two labels changes a count of places by at most `2 (m + 1)`. -/
theorem countPlaces_trans_swap_le (R : Finset (Fin m → Bool))
    (p : (Fin m → Bool) → (Fin (m + 1) → Fin (2 ^ m)) → Prop)
    (σ : (Fin m → Bool) ≃ Fin (2 ^ m)) (v v' : Fin (2 ^ m)) :
    countPlaces R p (σ.trans (Equiv.swap v v')) ≤ countPlaces R p σ + 2 * (m + 1) := by
  have hBcard : (univ.image (nbhdTuple (σ.symm v)) ∪
      univ.image (nbhdTuple (σ.symm v'))).card ≤ 2 * (m + 1) := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : (univ.image (nbhdTuple (σ.symm v))).card ≤ m + 1 :=
      Finset.card_image_le.trans (by simp)
    have h2 : (univ.image (nbhdTuple (σ.symm v'))).card ≤ m + 1 :=
      Finset.card_image_le.trans (by simp)
    omega
  have hsub : R.filter (fun w => p w (fun j => (σ.trans (Equiv.swap v v')) (nbhdTuple w j))) ⊆
      R.filter (fun w => p w (fun j => σ (nbhdTuple w j))) ∪
        (univ.image (nbhdTuple (σ.symm v)) ∪ univ.image (nbhdTuple (σ.symm v'))) := by
    intro w hw
    rw [Finset.mem_filter] at hw
    by_cases hwB : w ∈ univ.image (nbhdTuple (σ.symm v)) ∪ univ.image (nbhdTuple (σ.symm v'))
    · exact Finset.mem_union_right _ hwB
    · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hw.1, ?_⟩)
      have heq : (fun j => (σ.trans (Equiv.swap v v')) (nbhdTuple w j)) =
          fun j => σ (nbhdTuple w j) := by
        funext j
        rw [Equiv.trans_apply]
        refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
        · intro h
          apply hwB
          have h1 : nbhdTuple w j = σ.symm v := by rw [← h, σ.symm_apply_apply]
          obtain ⟨j', hj'⟩ := (exists_nbhdTuple_eq_comm w (σ.symm v)).1 ⟨j, h1⟩
          exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨j', Finset.mem_univ _, hj'⟩)
        · intro h
          apply hwB
          have h1 : nbhdTuple w j = σ.symm v' := by rw [← h, σ.symm_apply_apply]
          obtain ⟨j', hj'⟩ := (exists_nbhdTuple_eq_comm w (σ.symm v')).1 ⟨j, h1⟩
          exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨j', Finset.mem_univ _, hj'⟩)
      rw [← heq]
      exact hw.2
  calc countPlaces R p (σ.trans (Equiv.swap v v'))
      ≤ (R.filter (fun w => p w (fun j => σ (nbhdTuple w j))) ∪
        (univ.image (nbhdTuple (σ.symm v)) ∪ univ.image (nbhdTuple (σ.symm v')))).card :=
        Finset.card_le_card hsub
    _ ≤ (R.filter (fun w => p w (fun j => σ (nbhdTuple w j)))).card +
        (univ.image (nbhdTuple (σ.symm v)) ∪ univ.image (nbhdTuple (σ.symm v'))).card :=
        Finset.card_union_le _ _
    _ ≤ countPlaces R p σ + 2 * (m + 1) := Nat.add_le_add_left hBcard _

open scoped Classical in
/-- A count of the places of a region depends only on the labels of the places in the cells near
the region. -/
theorem countPlaces_congr (hb : b ≤ m) (Q : Finset (Fin b → Bool)) (R : Finset (Fin m → Bool))
    (hR : R ⊆ region hb Q) (p : (Fin m → Bool) → (Fin (m + 1) → Fin (2 ^ m)) → Prop)
    (σ σ' : (Fin m → Bool) ≃ Fin (2 ^ m))
    (h : ∀ u ∈ region hb (nearCells Q), σ u = σ' u) :
    countPlaces R p σ = countPlaces R p σ' := by
  unfold countPlaces
  congr 1
  refine Finset.filter_congr fun w hw => ?_
  have heq : (fun j => σ (nbhdTuple w j)) = fun j => σ' (nbhdTuple w j) := by
    funext j
    exact h _ (mem_region.2 (mem_nearCells.2
      ⟨cellOf hb w, mem_region.1 (hR hw), card_cellOf_nbhdTuple_ne_le hb w j⟩))
  rw [heq]

open scoped Classical in
/-- Double counting: the sum of a count of places over a set of labellings. -/
theorem sum_countPlaces (L : Finset ((Fin m → Bool) ≃ Fin (2 ^ m))) (R : Finset (Fin m → Bool))
    (p : (Fin m → Bool) → (Fin (m + 1) → Fin (2 ^ m)) → Prop) :
    ∑ σ ∈ L, (countPlaces R p σ : ℝ) =
      ∑ w ∈ R, ((L.filter (fun σ => p w (fun j => σ (nbhdTuple w j)))).card : ℝ) := by
  unfold countPlaces
  simp only [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_comm

/-- The denominator in the concentration bounds for a region: the number of the places in the
cells near the region, times the square of `2 (m + 1)`. -/
noncomputable def concDenom (hb : b ≤ m) (Q : Finset (Fin b → Bool)) : ℝ :=
  (region hb (nearCells Q)).card * (2 * ((m : ℝ) + 1)) ^ 2

theorem concDenom_pos (hb : b ≤ m) (Q : Finset (Fin b → Bool)) (hQ : Q.Nonempty) :
    0 < concDenom hb Q := by
  obtain ⟨q, hq⟩ := hQ
  have h1 : 0 < (nearCells Q).card := Finset.card_pos.2 ⟨q, subset_nearCells Q hq⟩
  have h2 : 0 < (region hb (nearCells Q)).card := by
    rw [card_region]
    exact Nat.mul_pos h1 (by positivity)
  have h3 : (0 : ℝ) < (region hb (nearCells Q)).card := by exact_mod_cast h2
  unfold concDenom
  positivity

open scoped Classical in
/-- **Concentration of a count of places, upper tail.** If every place of `R` has the property
for at most the proportion `ε` of the labellings, then the count is at least `ε |R| + t` for at
most the proportion `exp (-2 t ^ 2 / concDenom)` of the labellings. -/
theorem card_labellings_countPlaces_ge_le (hb : b ≤ m) (F : (Fin m → Bool) ≃ Fin (2 ^ m))
    (Q : Finset (Fin b → Bool)) (hQ : Q.Nonempty) (R : Finset (Fin m → Bool))
    (hR : R ⊆ region hb Q) (p : (Fin m → Bool) → (Fin (m + 1) → Fin (2 ^ m)) → Prop)
    (ε t : ℝ) (ht : 0 ≤ t)
    (hp : ∀ w ∈ R, (((labellings hb F).filter
      (fun σ => p w (fun j => σ (nbhdTuple w j)))).card : ℝ) ≤ ε * (labellings hb F).card) :
    (((labellings hb F).filter (fun σ => ε * R.card + t ≤ (countPlaces R p σ : ℝ))).card : ℝ) ≤
      Real.exp (-2 * t ^ 2 / concDenom hb Q) * (labellings hb F).card := by
  unfold labellings at hp ⊢
  have hLpos : (0 : ℝ) < (coloredBij (cellOf hb) (poolOf hb F)).card := by
    exact_mod_cast Finset.card_pos.2 ⟨F, self_mem_labellings hb F⟩
  have hfavg : favg (coloredBij (cellOf hb) (poolOf hb F))
      (fun σ => (countPlaces R p σ : ℝ)) ≤ ε * R.card := by
    rw [favg, sum_countPlaces, div_le_iff₀ hLpos]
    calc ∑ w ∈ R, (((coloredBij (cellOf hb) (poolOf hb F)).filter
          (fun σ => p w (fun j => σ (nbhdTuple w j)))).card : ℝ)
        ≤ ∑ _w ∈ R, ε * (coloredBij (cellOf hb) (poolOf hb F)).card := Finset.sum_le_sum hp
      _ = ε * R.card * (coloredBij (cellOf hb) (poolOf hb F)).card := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  have hconc := card_ge_le_of_swap_lipschitz (cellOf hb) (poolOf hb F)
    (fun σ => (countPlaces R p σ : ℝ)) (region hb (nearCells Q)) (2 * ((m : ℝ) + 1)) t
    (fun σ σ' h => by rw [countPlaces_congr hb Q R hR p σ σ' h])
    (fun σ _ v v' _ => by
      have h := countPlaces_trans_swap_le R p σ v v'
      have h' : (countPlaces R p (σ.trans (Equiv.swap v v')) : ℝ) ≤
          countPlaces R p σ + 2 * ((m : ℝ) + 1) := by exact_mod_cast h
      linarith)
    ht (concDenom_pos hb Q hQ)
  refine le_trans ?_ hconc
  exact_mod_cast Finset.card_le_card (fun σ hσ => by
    rw [Finset.mem_filter] at hσ ⊢
    exact ⟨hσ.1, le_trans (by linarith [hfavg]) hσ.2⟩)

open scoped Classical in
/-- **Concentration of a count of places, lower tail.** If every place of `R` has the property
for at least the proportion `ε` of the labellings, then the count is at most `ε |R| - t` for at
most the proportion `exp (-2 t ^ 2 / concDenom)` of the labellings. -/
theorem card_labellings_countPlaces_le_le (hb : b ≤ m) (F : (Fin m → Bool) ≃ Fin (2 ^ m))
    (Q : Finset (Fin b → Bool)) (hQ : Q.Nonempty) (R : Finset (Fin m → Bool))
    (hR : R ⊆ region hb Q) (p : (Fin m → Bool) → (Fin (m + 1) → Fin (2 ^ m)) → Prop)
    (ε t : ℝ) (ht : 0 ≤ t)
    (hp : ∀ w ∈ R, ε * (labellings hb F).card ≤ (((labellings hb F).filter
      (fun σ => p w (fun j => σ (nbhdTuple w j)))).card : ℝ)) :
    (((labellings hb F).filter (fun σ => (countPlaces R p σ : ℝ) ≤ ε * R.card - t)).card : ℝ) ≤
      Real.exp (-2 * t ^ 2 / concDenom hb Q) * (labellings hb F).card := by
  unfold labellings at hp ⊢
  have hLpos : (0 : ℝ) < (coloredBij (cellOf hb) (poolOf hb F)).card := by
    exact_mod_cast Finset.card_pos.2 ⟨F, self_mem_labellings hb F⟩
  have hfavg : ε * R.card ≤ favg (coloredBij (cellOf hb) (poolOf hb F))
      (fun σ => (countPlaces R p σ : ℝ)) := by
    rw [favg, sum_countPlaces, le_div_iff₀ hLpos]
    calc ε * R.card * (coloredBij (cellOf hb) (poolOf hb F)).card
        = ∑ _w ∈ R, ε * (coloredBij (cellOf hb) (poolOf hb F)).card := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ w ∈ R, (((coloredBij (cellOf hb) (poolOf hb F)).filter
          (fun σ => p w (fun j => σ (nbhdTuple w j)))).card : ℝ) := Finset.sum_le_sum hp
  have hconc := card_le_le_of_swap_lipschitz (cellOf hb) (poolOf hb F)
    (fun σ => (countPlaces R p σ : ℝ)) (region hb (nearCells Q)) (2 * ((m : ℝ) + 1)) t
    (fun σ σ' h => by rw [countPlaces_congr hb Q R hR p σ σ' h])
    (fun σ _ v v' _ => by
      have h := countPlaces_trans_swap_le R p σ v v'
      have h' : (countPlaces R p (σ.trans (Equiv.swap v v')) : ℝ) ≤
          countPlaces R p σ + 2 * ((m : ℝ) + 1) := by exact_mod_cast h
      linarith)
    ht (concDenom_pos hb Q hQ)
  refine le_trans ?_ hconc
  exact_mod_cast Finset.card_le_card (fun σ hσ => by
    rw [Finset.mem_filter] at hσ ⊢
    exact ⟨hσ.1, le_trans hσ.2 (by linarith [hfavg])⟩)

end PlaceCounts

section BadPart

variable {m b : ℕ}

/-- The number of the places of the region of `Q` at which the vertex `y` is free. -/
noncomputable def freeDeg (hb : b ≤ m) (H : Finset (Fin (2 ^ m) × Fin (2 ^ m)))
    (Q : Finset (Fin b → Bool)) (σ : (Fin m → Bool) ≃ Fin (2 ^ m)) (y : Fin (2 ^ m)) : ℕ :=
  countPlaces (region hb Q) (fun _ t => ∀ j, y ∉ rowSet H (t j)) σ

/-- The number of the places of the region of `Q` at which no vertex of `W₀` is free. -/
noncomputable def emptyCount (hb : b ≤ m) (H : Finset (Fin (2 ^ m) × Fin (2 ^ m)))
    (Q : Finset (Fin b → Bool)) (σ : (Fin m → Bool) ≃ Fin (2 ^ m))
    (W₀ : Finset (Fin (2 ^ m))) : ℕ :=
  countPlaces (region hb Q) (fun _ t => W₀ \ univ.biUnion (fun j => rowSet H (t j)) = ∅) σ

/-- **The bad event of a part** (the events G², G³ and G⁴ of Step 5). `Q` is the set of the cells
of the part, `T'` is its set of vertices after the allocation, `Tc ⊆ T'` is the common part with
the original part, and `ExT` is its exceptional set. The event holds if

* some vertex of `T'` is free at fewer than `dstar` places of the region, or
* for some `W₀ ⊆ Tc` with `w₀` elements, no vertex of `W₀` is free at more than a quarter of the
  places of the region, or
* for some `W₀ ⊆ Tc` with `w₁` elements that meets every `P(x)`, `x ∉ ExT`, in at most `ρ`
  vertices, no vertex of `W₀` is free at `mstar` or more places of the region. -/
def BadPart (hb : b ≤ m) (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (Q : Finset (Fin b → Bool))
    (T' Tc ExT : Finset (Fin (2 ^ m))) (w₀ w₁ : ℕ) (dstar mstar ρ : ℝ)
    (σ : (Fin m → Bool) ≃ Fin (2 ^ m)) : Prop :=
  (∃ y ∈ T', (freeDeg hb H Q σ y : ℝ) < dstar) ∨
  (∃ W₀ ∈ powersetCard w₀ Tc, ((region hb Q).card : ℝ) / 4 < emptyCount hb H Q σ W₀) ∨
  (∃ W₀ ∈ powersetCard w₁ Tc, (∀ x ∉ ExT, ((rowSet H x ∩ W₀).card : ℝ) ≤ ρ) ∧
    mstar ≤ (emptyCount hb H Q σ W₀ : ℝ))

/-- The bad event of a part depends only on the labels of the places in the cells near the
part. -/
theorem badPart_congr (hb : b ≤ m) (H : Finset (Fin (2 ^ m) × Fin (2 ^ m)))
    (Q : Finset (Fin b → Bool)) (T' Tc ExT : Finset (Fin (2 ^ m))) (w₀ w₁ : ℕ)
    (dstar mstar ρ : ℝ) (σ σ' : (Fin m → Bool) ≃ Fin (2 ^ m))
    (h : ∀ u ∈ region hb (nearCells Q), σ u = σ' u) :
    BadPart hb H Q T' Tc ExT w₀ w₁ dstar mstar ρ σ ↔
      BadPart hb H Q T' Tc ExT w₀ w₁ dstar mstar ρ σ' := by
  have h1 : ∀ y, freeDeg hb H Q σ y = freeDeg hb H Q σ' y := fun y =>
    countPlaces_congr hb Q _ (Finset.Subset.refl _) _ σ σ' h
  have h2 : ∀ W₀, emptyCount hb H Q σ W₀ = emptyCount hb H Q σ' W₀ := fun W₀ =>
    countPlaces_congr hb Q _ (Finset.Subset.refl _) _ σ σ' h
  unfold BadPart
  simp only [h1, h2]

/-- A filter grows when its predicate becomes weaker, for any decidability instances. -/
theorem filter_subset_filter_of_imp {α : Type*} (s : Finset α) (p q : α → Prop)
    (ip : DecidablePred p) (iq : DecidablePred q) (h : ∀ a ∈ s, p a → q a) :
    @Finset.filter α p ip s ⊆ @Finset.filter α q iq s := by
  intro a ha
  rw [Finset.mem_filter] at ha ⊢
  exact ⟨ha.1, h a ha.1 ha.2⟩

theorem card_le_add_three {α : Type*} [DecidableEq α] (S A₁ A₂ A₃ : Finset α)
    (h : S ⊆ A₁ ∪ A₂ ∪ A₃) (c₁ c₂ c₃ : ℝ) (h1 : (A₁.card : ℝ) ≤ c₁) (h2 : (A₂.card : ℝ) ≤ c₂)
    (h3 : (A₃.card : ℝ) ≤ c₃) : (S.card : ℝ) ≤ c₁ + c₂ + c₃ := by
  have h4 := Finset.card_le_card h
  have h5 := Finset.card_union_le (A₁ ∪ A₂) A₃
  have h6 := Finset.card_union_le A₁ A₂
  have h7 : (S.card : ℝ) ≤ (A₁.card : ℝ) + A₂.card + A₃.card := by
    exact_mod_cast (by omega : S.card ≤ A₁.card + A₂.card + A₃.card)
  linarith

theorem card_biUnion_le_mul {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → Finset β)
    (c : ℝ) (h : ∀ a ∈ S, ((f a).card : ℝ) ≤ c) : ((S.biUnion f).card : ℝ) ≤ S.card * c := by
  calc ((S.biUnion f).card : ℝ) ≤ ∑ a ∈ S, ((f a).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ S, c := Finset.sum_le_sum h
    _ = S.card * c := by rw [Finset.sum_const, nsmul_eq_mul]

open scoped Classical in
/-- **Claim 6: the bad event of a part is rare.** Assume the estimates of Claim 5 for the places
of the region: every vertex of `T'` is free at a place for at least the proportion `ε₄` of the
labellings (E4); for a set `W₀ ⊆ Tc` with `w₀` elements no vertex is free at a place for at most
the proportion `ε₂` (E2); and for a regular set `W₀` with `w₁` elements for at most the
proportion `ε₃` (E3). Then the proportion of the labellings with the bad event is at most the
sum of three terms, one for each of the events G², G³ and G⁴. -/
theorem card_labellings_badPart_le (hb : b ≤ m) (H : Finset (Fin (2 ^ m) × Fin (2 ^ m)))
    (F : (Fin m → Bool) ≃ Fin (2 ^ m)) (Q : Finset (Fin b → Bool)) (hQ : Q.Nonempty)
    (T' Tc ExT : Finset (Fin (2 ^ m))) (w₀ w₁ : ℕ) (dstar mstar ρ ε₂ ε₃ ε₄ : ℝ)
    (hE4 : ∀ w ∈ region hb Q, ∀ y ∈ T', ε₄ * (labellings hb F).card ≤
      (((labellings hb F).filter
        (fun σ => ∀ j, y ∉ rowSet H (σ (nbhdTuple w j)))).card : ℝ))
    (hE2 : ∀ w ∈ region hb Q, ∀ W₀ ∈ powersetCard w₀ Tc,
      (((labellings hb F).filter (fun σ => freeAt H σ w W₀ = ∅)).card : ℝ) ≤
        ε₂ * (labellings hb F).card)
    (hE3 : ∀ w ∈ region hb Q, ∀ W₀ ∈ powersetCard w₁ Tc,
      (∀ x ∉ ExT, ((rowSet H x ∩ W₀).card : ℝ) ≤ ρ) →
      (((labellings hb F).filter (fun σ => freeAt H σ w W₀ = ∅)).card : ℝ) ≤
        ε₃ * (labellings hb F).card)
    (hd : dstar ≤ ε₄ * (region hb Q).card)
    (h2 : ε₂ * (region hb Q).card ≤ (region hb Q).card / 4)
    (h3 : ε₃ * (region hb Q).card ≤ mstar) :
    (((labellings hb F).filter
        (fun σ => BadPart hb H Q T' Tc ExT w₀ w₁ dstar mstar ρ σ)).card : ℝ) ≤
      (T'.card * Real.exp (-2 * (ε₄ * (region hb Q).card - dstar) ^ 2 / concDenom hb Q) +
        (Tc.card.choose w₀ : ℝ) * Real.exp
          (-2 * ((region hb Q).card / 4 - ε₂ * (region hb Q).card) ^ 2 / concDenom hb Q) +
        (Tc.card.choose w₁ : ℝ) * Real.exp
          (-2 * (mstar - ε₃ * (region hb Q).card) ^ 2 / concDenom hb Q)) *
        (labellings hb F).card := by
  have hG2 : ∀ y ∈ T', (((labellings hb F).filter
      (fun σ => (freeDeg hb H Q σ y : ℝ) < dstar)).card : ℝ) ≤
      Real.exp (-2 * (ε₄ * (region hb Q).card - dstar) ^ 2 / concDenom hb Q) *
        (labellings hb F).card := by
    intro y hy
    have hconc := card_labellings_countPlaces_le_le hb F Q hQ (region hb Q)
      (Finset.Subset.refl _) (fun _ t => ∀ j, y ∉ rowSet H (t j)) ε₄
      (ε₄ * (region hb Q).card - dstar) (by linarith)
      (fun w hw => (hE4 w hw y hy).trans (by
        exact_mod_cast Finset.card_le_card
          (filter_subset_filter_of_imp _ _ _ _ _ (fun σ _ h => h))))
    refine le_trans ?_ hconc
    exact_mod_cast Finset.card_le_card (fun σ hσ => by
      rw [Finset.mem_filter] at hσ ⊢
      refine ⟨hσ.1, ?_⟩
      have h := hσ.2
      unfold freeDeg at h
      linarith)
  have hG3 : ∀ W₀ ∈ powersetCard w₀ Tc, (((labellings hb F).filter
      (fun σ => ((region hb Q).card : ℝ) / 4 < emptyCount hb H Q σ W₀)).card : ℝ) ≤
      Real.exp (-2 * ((region hb Q).card / 4 - ε₂ * (region hb Q).card) ^ 2 / concDenom hb Q) *
        (labellings hb F).card := by
    intro W₀ hW₀
    have hconc := card_labellings_countPlaces_ge_le hb F Q hQ (region hb Q)
      (Finset.Subset.refl _) (fun _ t => W₀ \ univ.biUnion (fun j => rowSet H (t j)) = ∅) ε₂
      ((region hb Q).card / 4 - ε₂ * (region hb Q).card) (by linarith)
      (fun w hw => le_trans (by
        exact_mod_cast Finset.card_le_card
          (filter_subset_filter_of_imp _ _ _ _ _ (fun σ _ h => h))) (hE2 w hw W₀ hW₀))
    refine le_trans ?_ hconc
    exact_mod_cast Finset.card_le_card (fun σ hσ => by
      rw [Finset.mem_filter] at hσ ⊢
      refine ⟨hσ.1, ?_⟩
      have h := hσ.2
      unfold emptyCount at h
      linarith)
  have hG4 : ∀ W₀ ∈ powersetCard w₁ Tc, (∀ x ∉ ExT, ((rowSet H x ∩ W₀).card : ℝ) ≤ ρ) →
      (((labellings hb F).filter
        (fun σ => mstar ≤ (emptyCount hb H Q σ W₀ : ℝ))).card : ℝ) ≤
      Real.exp (-2 * (mstar - ε₃ * (region hb Q).card) ^ 2 / concDenom hb Q) *
        (labellings hb F).card := by
    intro W₀ hW₀ hreg
    have hconc := card_labellings_countPlaces_ge_le hb F Q hQ (region hb Q)
      (Finset.Subset.refl _) (fun _ t => W₀ \ univ.biUnion (fun j => rowSet H (t j)) = ∅) ε₃
      (mstar - ε₃ * (region hb Q).card) (by linarith)
      (fun w hw => le_trans (by
        exact_mod_cast Finset.card_le_card
          (filter_subset_filter_of_imp _ _ _ _ _ (fun σ _ h => h))) (hE3 w hw W₀ hW₀ hreg))
    refine le_trans ?_ hconc
    exact_mod_cast Finset.card_le_card (fun σ hσ => by
      rw [Finset.mem_filter] at hσ ⊢
      refine ⟨hσ.1, ?_⟩
      have h := hσ.2
      unfold emptyCount at h
      linarith)
  have hcover : (labellings hb F).filter
      (fun σ => BadPart hb H Q T' Tc ExT w₀ w₁ dstar mstar ρ σ) ⊆
      (T'.biUnion (fun y => (labellings hb F).filter
        (fun σ => (freeDeg hb H Q σ y : ℝ) < dstar))) ∪
      ((powersetCard w₀ Tc).biUnion (fun W₀ => (labellings hb F).filter
        (fun σ => ((region hb Q).card : ℝ) / 4 < emptyCount hb H Q σ W₀))) ∪
      (((powersetCard w₁ Tc).filter
        (fun W₀ => ∀ x ∉ ExT, ((rowSet H x ∩ W₀).card : ℝ) ≤ ρ)).biUnion
        (fun W₀ => (labellings hb F).filter
          (fun σ => mstar ≤ (emptyCount hb H Q σ W₀ : ℝ)))) := by
    intro σ hσ
    rw [Finset.mem_filter] at hσ
    rcases hσ.2 with ⟨y, hy, h⟩ | ⟨W₀, hW₀, h⟩ | ⟨W₀, hW₀, hreg, h⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_filter.2 ⟨hσ.1, h⟩⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨W₀, hW₀, Finset.mem_filter.2 ⟨hσ.1, h⟩⟩))
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨W₀, Finset.mem_filter.2 ⟨hW₀, hreg⟩, Finset.mem_filter.2 ⟨hσ.1, h⟩⟩)
  have hc1 := card_biUnion_le_mul T' _ _ hG2
  have hc2 := card_biUnion_le_mul (powersetCard w₀ Tc) _ _ hG3
  rw [Finset.card_powersetCard] at hc2
  have hc3 := card_biUnion_le_mul ((powersetCard w₁ Tc).filter
    (fun W₀ => ∀ x ∉ ExT, ((rowSet H x ∩ W₀).card : ℝ) ≤ ρ)) _ _
    (fun W₀ hW₀ => hG4 W₀ (Finset.mem_filter.1 hW₀).1 (Finset.mem_filter.1 hW₀).2)
  have hcard3 : (((powersetCard w₁ Tc).filter
      (fun W₀ => ∀ x ∉ ExT, ((rowSet H x ∩ W₀).card : ℝ) ≤ ρ)).card : ℝ) ≤
      (Tc.card.choose w₁ : ℝ) := by
    have h' := Finset.card_filter_le (powersetCard w₁ Tc)
      (fun W₀ => ∀ x ∉ ExT, ((rowSet H x ∩ W₀).card : ℝ) ≤ ρ)
    rw [Finset.card_powersetCard] at h'
    exact_mod_cast h'
  have hc3' := hc3.trans (mul_le_mul_of_nonneg_right hcard3 (by positivity))
  have hfin := card_le_add_three _ _ _ _ hcover _ _ _ hc1 hc2 hc3'
  refine hfin.trans (le_of_eq ?_)
  ring

end BadPart

end Erdos1035Attempt

#print axioms Erdos1035Attempt.card_labellings_countPlaces_ge_le
#print axioms Erdos1035Attempt.card_labellings_countPlaces_le_le
#print axioms Erdos1035Attempt.card_labellings_badPart_le
#print axioms Erdos1035Attempt.badPart_congr
