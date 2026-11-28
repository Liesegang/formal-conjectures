import E1035.LocalLemma

/-!
# Theorem R, Step 7: Hall's condition in every region

This is a part of the assembly of Theorem R (`POLYNOMIAL_BOUND.md`). It is not checked on its
own: it imports files of this folder that are compiled separately. See `README.md`.

The first lemma is Lemma H of `Hall.lean` for a set of places and a set of vertices (not for
whole types), in the form of Hall's condition. The second lemma joins the regions: if the regions
cover the places, the candidates of a place of a region lie in the set of the region, these sets
are disjoint, and Hall's condition holds in every region, then there is an injection that maps
every place to one of its candidates.
-/

namespace Erdos1035Attempt

open Finset

section RegionMatching

/-- **Lemma H for a region, as Hall's condition.** The bipartite graph is given by the sets
`C w` of candidates of the places `w ∈ R`; the candidates lie in `T'`, and `T₀` is the set of the
"native" vertices. Under the four conditions of `Hall.lean`, every set `S ⊆ R` of places has at
least `|S|` candidates. -/
theorem card_le_card_biUnion_of_four_conditions {U Y : Type*} [DecidableEq U] [DecidableEq Y]
    (R : Finset U) (T' T₀ : Finset Y) (C : U → Finset Y) (mstar dstar w0 : ℕ)
    (hcard : R.card = T'.card) (hC : ∀ w ∈ R, C w ⊆ T')
    (H1 : ∀ w ∈ R, mstar ≤ (C w ∩ T₀).card)
    (H2 : ∀ y ∈ T', dstar ≤ (R.filter (fun w => y ∈ C w)).card)
    (H3 : ∀ W₀, W₀ ⊆ T₀ → W₀.card = w0 →
      4 * (R.filter (fun w => Disjoint (C w) W₀)).card ≤ R.card)
    (H4 : ∀ W, W ⊆ T₀ → R.card ≤ 3 * W.card →
      ∃ W₀, W₀ ⊆ W ∧ (R.filter (fun w => Disjoint (C w) W₀)).card < mstar)
    (hforeign : (T' \ T₀).card ≤ w0) (hw : 2 * w0 ≤ dstar) (hw6 : 6 * w0 ≤ R.card)
    (S : Finset U) (hSR : S ⊆ R) : S.card ≤ (S.biUnion C).card := by
  by_contra hS
  rw [not_le] at hS
  -- `NS` is the set of the candidates of the places of `S`, `W` its complement in `T'`
  obtain ⟨NS, hNS⟩ : ∃ NS, NS = S.biUnion C := ⟨_, rfl⟩
  rw [← hNS] at hS
  obtain ⟨W, hW⟩ : ∃ W, W = T' \ NS := ⟨_, rfl⟩
  have hCsub : ∀ w ∈ S, C w ⊆ NS := by
    intro w hw
    rw [hNS]
    exact Finset.subset_biUnion_of_mem C hw
  have hNST : NS ⊆ T' := by
    rw [hNS]
    exact Finset.biUnion_subset.2 fun w hw => hC w (hSR hw)
  have hN : T'.card = NS.card + W.card := by
    rw [hW, Finset.card_sdiff_of_subset hNST]
    have := Finset.card_le_card hNST
    omega
  have hSle : S.card ≤ R.card := Finset.card_le_card hSR
  -- `S` is non-empty and has more than `mstar` places
  have hSpos : 0 < S.card := by omega
  obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp hSpos
  have hm : mstar < S.card := by
    have h1 := H1 w₁ (hSR hw₁)
    have h2 : (C w₁ ∩ T₀).card ≤ NS.card :=
      Finset.card_le_card (Finset.inter_subset_left.trans (hCsub w₁ hw₁))
    omega
  -- no place of `S` has a candidate in `W`
  have hSsub : ∀ W₀, W₀ ⊆ W →
      S.card ≤ (R.filter (fun w => Disjoint (C w) W₀)).card := by
    intro W₀ hW₀
    apply Finset.card_le_card
    intro w hw
    rw [Finset.mem_filter]
    refine ⟨hSR hw, ?_⟩
    rw [Finset.disjoint_left]
    intro y hy hy'
    have hyW : y ∈ W := hW₀ hy'
    rw [hW, Finset.mem_sdiff] at hyW
    exact hyW.2 (hCsub w hw hy)
  -- `W` is non-empty; one of its vertices shows that `S` is not too large
  have hWpos : 0 < W.card := by omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hWpos
  have hy' : y ∈ T' ∧ y ∉ NS := by
    rw [hW, Finset.mem_sdiff] at hy
    exact hy
  have hWd : dstar + S.card ≤ R.card := by
    have h2 := H2 y hy'.1
    have hsub : R.filter (fun w => y ∈ C w) ⊆ R \ S := by
      intro w hw
      rw [Finset.mem_filter] at hw
      rw [Finset.mem_sdiff]
      exact ⟨hw.1, fun hwS => hy'.2 (hCsub w hwS hw.2)⟩
    have h3 := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hSR] at h3
    omega
  -- most of `W` lies in `T₀`
  have hWT : W.card ≤ (W ∩ T₀).card + w0 := by
    have hsub : W ⊆ (W ∩ T₀) ∪ (T' \ T₀) := by
      intro z hz
      by_cases hzT : z ∈ T₀
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, hzT⟩)
      · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, hzT⟩)
        rw [hW, Finset.mem_sdiff] at hz
        exact hz.1
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (W ∩ T₀) (T' \ T₀)
    omega
  by_cases hcase : R.card ≤ 3 * (W ∩ T₀).card
  · -- `W ∩ T₀` is large: use `H4`
    obtain ⟨W₀, hW₀, hZ⟩ := H4 (W ∩ T₀) Finset.inter_subset_right hcase
    have := hSsub W₀ (hW₀.trans Finset.inter_subset_left)
    omega
  · -- `W` is small, so `S` is more than half of the places: use `H3`
    rw [not_le] at hcase
    have hbig : w0 ≤ (W ∩ T₀).card := by omega
    obtain ⟨W₀, hW₀, hW₀c⟩ := Finset.exists_subset_card_eq hbig
    have h3 := H3 W₀ (hW₀.trans Finset.inter_subset_right) hW₀c
    have := hSsub W₀ (hW₀.trans Finset.inter_subset_left)
    omega

/-- **Joining the regions.** If the regions cover the places, the candidates of a place of a
region lie in the set of the region, the sets of different regions are disjoint, and Hall's
condition holds inside every region, then there is an injection that maps every place to one of
its candidates. -/
theorem exists_injective_of_regions {U Y κ : Type*} [Fintype κ] [DecidableEq U] [DecidableEq Y]
    (Rk : κ → Finset U) (T'k : κ → Finset Y) (C : U → Finset Y)
    (hcover : ∀ w, ∃ k, w ∈ Rk k)
    (hT'disj : ∀ k k', k ≠ k' → Disjoint (T'k k) (T'k k'))
    (hC : ∀ k, ∀ w ∈ Rk k, C w ⊆ T'k k)
    (hHall : ∀ k, ∀ S, S ⊆ Rk k → S.card ≤ (S.biUnion C).card) :
    ∃ g : U → Y, Function.Injective g ∧ ∀ w, g w ∈ C w := by
  rw [← Finset.all_card_le_biUnion_card_iff_exists_injective]
  intro S
  have h1 : S ⊆ univ.biUnion (fun k => S ∩ Rk k) := by
    intro w hw
    obtain ⟨k, hk⟩ := hcover w
    exact Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_inter.2 ⟨hw, hk⟩⟩
  have hdisj : ∀ k ∈ (univ : Finset κ), ∀ k' ∈ (univ : Finset κ), k ≠ k' →
      Disjoint ((S ∩ Rk k).biUnion C) ((S ∩ Rk k').biUnion C) := by
    intro k _ k' _ hne
    exact Finset.disjoint_of_subset_left
      (Finset.biUnion_subset.2 fun w hw => hC k w (Finset.mem_inter.1 hw).2)
      (Finset.disjoint_of_subset_right
        (Finset.biUnion_subset.2 fun w hw => hC k' w (Finset.mem_inter.1 hw).2)
        (hT'disj k k' hne))
  have h2 : univ.biUnion (fun k => (S ∩ Rk k).biUnion C) ⊆ S.biUnion C := by
    intro y hy
    obtain ⟨k, _, hy⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨w, hw, hyw⟩ := Finset.mem_biUnion.1 hy
    exact Finset.mem_biUnion.2 ⟨w, (Finset.mem_inter.1 hw).1, hyw⟩
  calc S.card ≤ (univ.biUnion (fun k => S ∩ Rk k)).card := Finset.card_le_card h1
    _ ≤ ∑ k, (S ∩ Rk k).card := Finset.card_biUnion_le
    _ ≤ ∑ k, ((S ∩ Rk k).biUnion C).card :=
        Finset.sum_le_sum fun k _ => hHall k _ Finset.inter_subset_right
    _ = (univ.biUnion (fun k => (S ∩ Rk k).biUnion C)).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ (S.biUnion C).card := Finset.card_le_card h2

end RegionMatching

section RegularSubsets

/-- **Claim 7, in general.** Let every set `A x` contain at most the proportion `α` of `W`. If
the number of the sets times `exp (-2 t ^ 2 / w₁)` is less than `1`, then some `W₀ ⊆ W` with `w₁`
elements meets every `A x` in fewer than `α w₁ + t` elements. -/
theorem exists_subset_card_inter_lt {X Y : Type*} [Fintype X] [DecidableEq Y] (W : Finset Y)
    (w₁ : ℕ) (hw₁ : w₁ ≤ W.card) (hw₁pos : 0 < w₁) (A : X → Finset Y) (α t : ℝ) (ht : 0 ≤ t)
    (hA : ∀ x, ((A x ∩ W).card : ℝ) ≤ α * W.card)
    (hsum : (Fintype.card X : ℝ) * Real.exp (-2 * t ^ 2 / w₁) < 1) :
    ∃ W₀, W₀ ⊆ W ∧ W₀.card = w₁ ∧ ∀ x, ((A x ∩ W₀).card : ℝ) < α * w₁ + t := by
  have hcardZ : Fintype.card {y // y ∈ W} = W.card := Fintype.card_coe W
  obtain ⟨W₀', hW₀'card, hW₀'⟩ := exists_finset_card_inter_lt (Z := {y // y ∈ W}) w₁
    (by rw [hcardZ]; exact hw₁) hw₁pos (fun x => (A x).subtype (fun y => y ∈ W)) α t ht
    (fun x => by
      show (((A x).subtype (fun y => y ∈ W)).card : ℝ) ≤ α * (Fintype.card {y // y ∈ W} : ℝ)
      rw [hcardZ, Finset.card_subtype, Finset.filter_mem_eq_inter]
      exact hA x) hsum
  refine ⟨W₀'.map (Function.Embedding.subtype _), ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.1 hy
    exact z.2
  · rw [Finset.card_map, hW₀'card]
  · intro x
    have hmap : A x ∩ W₀'.map (Function.Embedding.subtype _) =
        ((A x).subtype (fun y => y ∈ W) ∩ W₀').map (Function.Embedding.subtype _) := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_map, Function.Embedding.coe_subtype,
        Finset.mem_subtype]
      constructor
      · rintro ⟨hy, z, hz, rfl⟩
        exact ⟨z, ⟨hy, hz⟩, rfl⟩
      · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
        exact ⟨hz1, z, hz2, rfl⟩
    rw [hmap, Finset.card_map]
    exact hW₀' x

end RegularSubsets

section FreeMatching

variable {m b : ℕ}

/-- **Step 7 (Lemma H in all regions).** Let `σ` be a labelling of `X` for which no bad event of
a place and no bad event of a part occurs, and let every large subset of the native vertices of a
part contain a regular set (`hreg`, Claim 7). Then there is an injection `g` from the places to
`Y` such that `g w` is free at `w` for every place `w`. -/
theorem exists_injective_free {κ : Type*} [Fintype κ] (hb : b ≤ m)
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m))) (Qk : κ → Finset (Fin b → Bool))
    (hQdisj : ∀ k k', k ≠ k' → Disjoint (Qk k) (Qk k')) (hQcover : ∀ q, ∃ k, q ∈ Qk k)
    (T'k Tck Exk : κ → Finset (Fin (2 ^ m)))
    (hT'disj : ∀ k k', k ≠ k' → Disjoint (T'k k) (T'k k')) (hTc : ∀ k, Tck k ⊆ T'k k)
    (hT'card : ∀ k, (T'k k).card = (Qk k).card * 2 ^ (m - b))
    (w₀ w₁ : κ → ℕ) (dstar mstar ρ : κ → ℝ)
    (hforeign : ∀ k, (T'k k \ Tck k).card ≤ w₀ k)
    (hw : ∀ k, 2 * (w₀ k : ℝ) ≤ dstar k) (hw6 : ∀ k, 6 * w₀ k ≤ (T'k k).card)
    (hreg : ∀ k, ∀ W, W ⊆ Tck k → (T'k k).card ≤ 3 * W.card →
      ∃ W₀, W₀ ⊆ W ∧ W₀.card = w₁ k ∧ ∀ x ∉ Exk k, ((rowSet H x ∩ W₀).card : ℝ) ≤ ρ k)
    (σ : (Fin m → Bool) ≃ Fin (2 ^ m))
    (hBP : ∀ w k, cellOf hb w ∈ Qk k → mstar k ≤ ((freeAt H σ w (Tck k)).card : ℝ))
    (hBG : ∀ k, ¬ BadPart hb H (Qk k) (T'k k) (Tck k) (Exk k) (w₀ k) (w₁ k) (dstar k)
      (mstar k) (ρ k) σ) :
    ∃ g : (Fin m → Bool) → Fin (2 ^ m), Function.Injective g ∧
      ∀ w, g w ∈ freeAt H σ w univ := by
  classical
  -- the candidates of a place: the free vertices of the set of its region
  obtain ⟨C, hCdef⟩ : ∃ C : (Fin m → Bool) → Finset (Fin (2 ^ m)), ∀ w, C w =
      univ.biUnion (fun k => if cellOf hb w ∈ Qk k then freeAt H σ w (T'k k) else ∅) :=
    ⟨_, fun _ => rfl⟩
  have hCeq : ∀ k, ∀ w ∈ region hb (Qk k), C w = freeAt H σ w (T'k k) := by
    intro k w hw
    rw [mem_region] at hw
    rw [hCdef]
    ext y
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨k', _, hy⟩
      by_cases hk' : cellOf hb w ∈ Qk k'
      · rw [if_pos hk'] at hy
        have hkk : k' = k := by
          by_contra hne
          exact (Finset.disjoint_left.1 (hQdisj k' k hne)) hk' hw
        rw [hkk] at hy
        exact hy
      · rw [if_neg hk'] at hy
        exact absurd hy (Finset.notMem_empty y)
    · intro hy
      exact ⟨k, Finset.mem_univ _, by rw [if_pos hw]; exact hy⟩
  have hCfree : ∀ w, C w ⊆ freeAt H σ w univ := by
    intro w y hy
    obtain ⟨k, hk⟩ := hQcover (cellOf hb w)
    rw [hCeq k w (mem_region.2 hk)] at hy
    exact mem_freeAt.2 ⟨Finset.mem_univ _, (mem_freeAt.1 hy).2⟩
  have hHall : ∀ k, ∀ S, S ⊆ region hb (Qk k) → S.card ≤ (S.biUnion C).card := by
    intro k
    have hRcard : (region hb (Qk k)).card = (T'k k).card := by rw [card_region, hT'card]
    have hG2 : ∀ y ∈ T'k k, dstar k ≤ (freeDeg hb H (Qk k) σ y : ℝ) := fun y hy =>
      not_lt.1 fun hlt => hBG k (Or.inl ⟨y, hy, hlt⟩)
    have hG3 : ∀ W₀ ∈ powersetCard (w₀ k) (Tck k),
        (emptyCount hb H (Qk k) σ W₀ : ℝ) ≤ ((region hb (Qk k)).card : ℝ) / 4 :=
      fun W₀ hW₀ => not_lt.1 fun hlt => hBG k (Or.inr (Or.inl ⟨W₀, hW₀, hlt⟩))
    have hG4 : ∀ W₀ ∈ powersetCard (w₁ k) (Tck k),
        (∀ x ∉ Exk k, ((rowSet H x ∩ W₀).card : ℝ) ≤ ρ k) →
        (emptyCount hb H (Qk k) σ W₀ : ℝ) < mstar k :=
      fun W₀ hW₀ hr => not_le.1 fun hle => hBG k (Or.inr (Or.inr ⟨W₀, hW₀, hr, hle⟩))
    -- the places without a candidate in `W₀` are counted by `emptyCount`
    have hempty : ∀ W₀, W₀ ⊆ T'k k →
        ((region hb (Qk k)).filter (fun w => Disjoint (C w) W₀)).card ≤
          emptyCount hb H (Qk k) σ W₀ := by
      intro W₀ hW₀
      refine Finset.card_le_card (filter_subset_filter_of_imp _ _ _ _ _ (fun w hw hdis => ?_))
      refine Finset.eq_empty_of_forall_notMem fun y hy => ?_
      have hy' := Finset.mem_sdiff.1 hy
      have hyC : y ∈ C w := by
        rw [hCeq k w hw]
        exact Finset.mem_sdiff.2 ⟨hW₀ hy'.1, hy'.2⟩
      exact (Finset.disjoint_left.1 hdis) hyC hy'.1
    refine card_le_card_biUnion_of_four_conditions (region hb (Qk k)) (T'k k) (Tck k) C
      ⌈mstar k⌉₊ ⌈dstar k⌉₊ (w₀ k) hRcard
      (fun w hw => by rw [hCeq k w hw]; exact Finset.sdiff_subset) ?_ ?_ ?_ ?_ (hforeign k) ?_
      (by rw [hRcard]; exact hw6 k)
    · intro w hw
      have h1 : C w ∩ Tck k = freeAt H σ w (Tck k) := by
        rw [hCeq k w hw]
        ext y
        simp only [Finset.mem_inter, mem_freeAt]
        constructor
        · rintro ⟨⟨-, h⟩, hy⟩
          exact ⟨hy, h⟩
        · rintro ⟨hy, h⟩
          exact ⟨⟨hTc k hy, h⟩, hy⟩
      rw [h1]
      exact Nat.ceil_le.2 (hBP w k (mem_region.1 hw))
    · intro y hy
      have h1 : freeDeg hb H (Qk k) σ y ≤
          ((region hb (Qk k)).filter (fun w => y ∈ C w)).card := by
        refine Finset.card_le_card (filter_subset_filter_of_imp _ _ _ _ _ (fun w hw h => ?_))
        rw [hCeq k w hw]
        exact mem_freeAt.2 ⟨hy, h⟩
      exact (Nat.ceil_le.2 (hG2 y hy)).trans h1
    · intro W₀ hW₀ hW₀c
      have h1 := hempty W₀ (hW₀.trans (hTc k))
      have h2 := hG3 W₀ (Finset.mem_powersetCard.2 ⟨hW₀, hW₀c⟩)
      have h3 : ((((region hb (Qk k)).filter (fun w => Disjoint (C w) W₀)).card : ℕ) : ℝ) ≤
          emptyCount hb H (Qk k) σ W₀ := by exact_mod_cast h1
      have h4 : (4 : ℝ) * (((region hb (Qk k)).filter
          (fun w => Disjoint (C w) W₀)).card : ℝ) ≤ (region hb (Qk k)).card := by linarith
      exact_mod_cast h4
    · intro W hW hWcard
      obtain ⟨W₀, hW₀W, hW₀c, hW₀reg⟩ := hreg k W hW (by rw [← hRcard]; exact hWcard)
      refine ⟨W₀, hW₀W, ?_⟩
      have h1 := hempty W₀ ((hW₀W.trans hW).trans (hTc k))
      have h2 := hG4 W₀ (Finset.mem_powersetCard.2 ⟨hW₀W.trans hW, hW₀c⟩) hW₀reg
      have h3 : ((((region hb (Qk k)).filter (fun w => Disjoint (C w) W₀)).card : ℕ) : ℝ) <
          mstar k := lt_of_le_of_lt (by exact_mod_cast h1) h2
      exact Nat.lt_ceil.2 h3
    · have h1 := (hw k).trans (Nat.le_ceil (dstar k))
      exact_mod_cast h1
  obtain ⟨g, hginj, hg⟩ := exists_injective_of_regions (fun k => region hb (Qk k)) T'k C
    (fun w => by
      obtain ⟨k, hk⟩ := hQcover (cellOf hb w)
      exact ⟨k, mem_region.2 hk⟩)
    hT'disj (fun k w hw => by rw [hCeq k w hw]; exact Finset.sdiff_subset) hHall
  exact ⟨g, hginj, fun w => hCfree w (hg w)⟩

/-- A vertex that is free at the place `a'` is not adjacent in `H` to the label of a place at
Hamming distance at most `1` from `a'`. -/
theorem notMem_of_mem_freeAt (H : Finset (Fin (2 ^ m) × Fin (2 ^ m)))
    (σ : (Fin m → Bool) ≃ Fin (2 ^ m)) (a a' : Fin m → Bool) (y : Fin (2 ^ m))
    (hy : y ∈ freeAt H σ a' univ) (h : (univ.filter (fun i => a i ≠ a' i)).card ≤ 1) :
    (σ a, y) ∉ H := by
  have h' : (univ.filter (fun i => a' i ≠ a i)).card ≤ 1 := by
    have heq : univ.filter (fun i => a' i ≠ a i) = univ.filter (fun i => a i ≠ a' i) :=
      Finset.filter_congr fun i _ => ne_comm
    rw [heq]
    exact h
  obtain ⟨j, hj⟩ := (exists_nbhdTuple_eq_iff a' a).2 h'
  have h1 := (mem_freeAt.1 hy).2 j
  rw [hj] at h1
  intro hH
  exact h1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hH⟩)

end FreeMatching

end Erdos1035Attempt

#print axioms Erdos1035Attempt.card_le_card_biUnion_of_four_conditions
#print axioms Erdos1035Attempt.exists_injective_of_regions
#print axioms Erdos1035Attempt.exists_subset_card_inter_lt
#print axioms Erdos1035Attempt.exists_injective_free
#print axioms Erdos1035Attempt.notMem_of_mem_freeAt
