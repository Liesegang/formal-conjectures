import E1035.Decomposition
import E1035.Allocation

/-!
# Theorem R, Steps 1 and 2: the big parts and their regions

This is a part of the assembly of Theorem R (`POLYNOMIAL_BOUND.md`). It is not checked on its
own: it imports the files `Decomposition.lean` and `Allocation.lean` of this folder, which are
compiled separately. See `README.md`.
-/

namespace Erdos1035Attempt

open Finset

section Regions

/-- **Steps 1 and 2.** The big parts of the decomposition of Lemma M, their exceptional sets,
and the allocation of cells: every big part `T` gets a set `T' T` of vertices and a set `Q T` of
cells such that the sets `T' T` partition the vertices, the sets `Q T` partition the cells, and
`T' T` has `|Q T|` times the size of a cell. -/
theorem exists_regions (m b b₂ : ℕ) (hb : b ≤ m) (H : Finset (Fin (2 ^ m) × Fin (2 ^ m)))
    (δ η κ φ σ D : ℝ) (hη : 0 < η) (hη' : η ≤ 1 / 4) (hκ : 0 < κ) (hκM : 1 ≤ κ * 2 ^ m)
    (hφ : 0 < φ) (hφ' : φ ≤ 1 / 2) (hD : 0 ≤ D) (hσ0 : 0 ≤ σ) (hσ' : σ ≤ 1 / 2)
    (hdeg : ∀ y, ((colSet H y).card : ℝ) ≤ δ * 2 ^ m)
    (hσ : (1 + 2 * δ / (η * κ)) * (2 : ℝ) ^ (-D) ≤ σ)
    (hthr : (2 : ℝ) ^ b₂ * 2 ^ (m - b) ≤ 2 ^ m *
      (2 : ℝ) ^ (-(2 * δ / (η * κ)) * Real.logb 2 (2 / (η * φ)) - (2 * δ / (η * κ) + 1) * D)) :
    ∃ (bigs : Finset (Finset (Fin (2 ^ m))))
      (Ex T' : Finset (Fin (2 ^ m)) → Finset (Fin (2 ^ m)))
      (Q : Finset (Fin (2 ^ m)) → Finset (Fin b → Bool)),
      (∀ T ∈ bigs, ∀ T₂ ∈ bigs, T ≠ T₂ → Disjoint T T₂) ∧
      (∀ T ∈ bigs, (2 : ℝ) ^ b₂ * 2 ^ (m - b) < T.card) ∧
      (∀ T ∈ bigs, ∀ C ⊆ T, φ * T.card ≤ C.card →
        ((univ.filter (fun x => x ∉ Ex T ∧
          η * C.card < ((rowSet H x ∩ C).card : ℝ))).card : ℝ) < κ * 2 ^ m) ∧
      (∀ T ∈ bigs, ∀ x, x ∉ Ex T → ((rowSet H x ∩ T).card : ℝ) < η / 8 * T.card) ∧
      (∀ T ∈ bigs, ((Ex T).card : ℝ) ≤ 10 * δ / η * 2 ^ m + 2 * δ / (η * κ)) ∧
      (∀ x, ∑ T ∈ bigs.filter (fun T => x ∈ Ex T), (T.card : ℝ) ≤
        10 / η * (rowSet H x).card) ∧
      (∀ T ∈ bigs, ∀ T₂ ∈ bigs, T ≠ T₂ → Disjoint (T' T) (T' T₂)) ∧
      bigs.biUnion T' = univ ∧
      (∀ T ∈ bigs, (T' T).card = (Q T).card * 2 ^ (m - b)) ∧
      (∀ T ∈ bigs, ∀ T₂ ∈ bigs, T ≠ T₂ → Disjoint (Q T) (Q T₂)) ∧
      bigs.biUnion Q = univ ∧
      (∀ T ∈ bigs, ((T \ T' T).card : ℝ) ≤ 1 / 2 ^ b₂ * T.card) ∧
      (∀ T ∈ bigs, ((T' T \ T).card : ℝ) ≤ (2 * σ + 2 * (1 / 2 ^ b₂)) * T.card) := by
  classical
  have hcard : (Fintype.card (Fin (2 ^ m)) : ℝ) = 2 ^ m := by
    rw [Fintype.card_fin]
    push_cast
    rfl
  obtain ⟨part, Ex₀, hp1, hp2, ha, hb1, hb2, hc, hd⟩ := exists_marked_partition H δ η κ φ hη hη'
    hκ (by rw [hcard]; exact hκM) hφ hφ' (fun y => by rw [hcard]; exact hdeg y)
  simp only [hcard] at ha hb2 hd
  have hEx : ∀ y y', part y = part y' → Ex₀ y = Ex₀ y' := by
    intro y y' h
    have h1 : y' ∈ part y := by
      rw [h]
      exact hp1 y'
    exact ((hp2 y y' h1).2).symm
  -- the big parts
  obtain ⟨bigs, hbigmem⟩ : ∃ bigs : Finset (Finset (Fin (2 ^ m))), ∀ T, T ∈ bigs ↔
      (∃ y, part y = T) ∧ (2 : ℝ) ^ b₂ * 2 ^ (m - b) < T.card :=
    ⟨(univ.image part).filter (fun T => (2 : ℝ) ^ b₂ * 2 ^ (m - b) < T.card), fun T => by simp⟩
  -- the exceptional set of a part
  obtain ⟨ExOf, hExOf⟩ : ∃ ExOf : Finset (Fin (2 ^ m)) → Finset (Fin (2 ^ m)),
      ∀ y, ExOf (part y) = Ex₀ y := by
    refine ⟨fun T => if h : ∃ y, part y = T then Ex₀ h.choose else ∅, fun y => ?_⟩
    have h : ∃ y', part y' = part y := ⟨y, rfl⟩
    simp only [dif_pos h]
    exact hEx _ _ h.choose_spec
  have hdisj : ∀ y y', part y ≠ part y' → Disjoint (part y) (part y') := by
    intro y y' hne
    rw [Finset.disjoint_left]
    intro z hz hz'
    exact hne (((hp2 y z hz).1).symm.trans (hp2 y' z hz').1)
  have hbigdisj : ∀ T ∈ bigs, ∀ T₂ ∈ bigs, T ≠ T₂ → Disjoint T T₂ := by
    intro T hT T₂ hT₂ hne
    obtain ⟨⟨y, rfl⟩, -⟩ := (hbigmem T).1 hT
    obtain ⟨⟨y', rfl⟩, -⟩ := (hbigmem T₂).1 hT₂
    exact hdisj y y' hne
  -- the vertices outside the big parts lie in small parts
  have hsmall : ((univ \ univ.biUnion (fun k : bigs => (k : Finset (Fin (2 ^ m))))).card : ℝ) ≤
      σ * Fintype.card (Fin (2 ^ m)) := by
    have hsub : univ \ univ.biUnion (fun k : bigs => (k : Finset (Fin (2 ^ m)))) ⊆
        univ.filter (fun y => ((part y).card : ℝ) ≤ 2 ^ m * (2 : ℝ) ^
          (-(2 * δ / (η * κ)) * Real.logb 2 (2 / (η * φ)) - (2 * δ / (η * κ) + 1) * D)) := by
      intro y hy
      rw [Finset.mem_sdiff] at hy
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hcon
      rw [not_le] at hcon
      have hbig : part y ∈ bigs := (hbigmem _).2 ⟨⟨y, rfl⟩, lt_of_le_of_lt hthr hcon⟩
      exact hy.2 (Finset.mem_biUnion.2 ⟨⟨part y, hbig⟩, Finset.mem_univ _, hp1 y⟩)
    have h2m : (0 : ℝ) ≤ 2 ^ m := by positivity
    rw [hcard]
    calc ((univ \ univ.biUnion (fun k : bigs => (k : Finset (Fin (2 ^ m))))).card : ℝ)
        ≤ ((univ.filter (fun y => ((part y).card : ℝ) ≤ 2 ^ m * (2 : ℝ) ^
            (-(2 * δ / (η * κ)) * Real.logb 2 (2 / (η * φ)) -
              (2 * δ / (η * κ) + 1) * D))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (1 + 2 * δ / (η * κ)) * (2 : ℝ) ^ (-D) * 2 ^ m := hd D hD
      _ ≤ σ * 2 ^ m := mul_le_mul_of_nonneg_right hσ h2m
  have hkdisj : ∀ k k' : bigs, k ≠ k' →
      Disjoint (k : Finset (Fin (2 ^ m))) (k' : Finset (Fin (2 ^ m))) :=
    fun k k' hne => hbigdisj k.1 k.2 k'.1 k'.2 (fun h => hne (Subtype.ext h))
  have hsplit : ((univ \ univ.biUnion (fun k : bigs => (k : Finset (Fin (2 ^ m))))).card : ℝ) +
      ∑ k : bigs, (((k : Finset (Fin (2 ^ m))).card : ℕ) : ℝ) = 2 ^ m := by
    have h1 : (univ.biUnion (fun k : bigs => (k : Finset (Fin (2 ^ m))))).card =
        ∑ k : bigs, (k : Finset (Fin (2 ^ m))).card :=
      Finset.card_biUnion (fun k _ k' _ hne => hkdisj k k' hne)
    have h2 := Finset.card_sdiff_add_card_inter (univ : Finset (Fin (2 ^ m)))
      (univ.biUnion (fun k : bigs => (k : Finset (Fin (2 ^ m)))))
    rw [Finset.univ_inter, h1, Finset.card_univ] at h2
    have h3 : (((univ \ univ.biUnion (fun k : bigs => (k : Finset (Fin (2 ^ m))))).card +
        ∑ k : bigs, (k : Finset (Fin (2 ^ m))).card : ℕ) : ℝ) =
        (Fintype.card (Fin (2 ^ m)) : ℝ) := by exact_mod_cast h2
    rw [hcard] at h3
    push_cast at h3
    exact h3
  have hhalf : (Fintype.card (Fin (2 ^ m)) : ℝ) ≤
      2 * ∑ k : bigs, (((k : Finset (Fin (2 ^ m))).card : ℕ) : ℝ) := by
    rw [hcard] at hsmall ⊢
    have h2m : (0 : ℝ) ≤ 2 ^ m := by positivity
    nlinarith
  have hbig' : ∀ k : bigs, ((2 ^ (m - b) : ℕ) : ℝ) ≤
      1 / 2 ^ b₂ * (((k : Finset (Fin (2 ^ m))).card : ℕ) : ℝ) := by
    intro k
    have h1 := ((hbigmem k.1).1 k.2).2
    have h2 : (0 : ℝ) < 2 ^ b₂ := by positivity
    rw [one_div, inv_mul_eq_div, le_div_iff₀ h2]
    push_cast
    linarith
  have hY : Fintype.card (Fin (2 ^ m)) = 2 ^ b * 2 ^ (m - b) := by
    rw [Fintype.card_fin, ← pow_add, Nat.add_sub_cancel' hb]
  obtain ⟨T'₀, cnt, hT'disj, hT'union, hT'card, hcnt, hloss, hgain⟩ := exists_allocation
    (fun k : bigs => (k : Finset (Fin (2 ^ m)))) hkdisj (2 ^ (m - b)) (2 ^ b) (by positivity) hY
    σ (1 / 2 ^ b₂) hσ0 (by positivity) hsmall hbig' hhalf
  obtain ⟨Q₀, hQdisj, hQunion, hQcard⟩ := exists_partition_card (K := bigs)
    (Q := Fin b → Bool) cnt (by rw [hcnt]; simp)
  refine ⟨bigs, ExOf, fun T => if h : T ∈ bigs then T'₀ ⟨T, h⟩ else ∅,
    fun T => if h : T ∈ bigs then Q₀ ⟨T, h⟩ else ∅, hbigdisj,
    fun T hT => ((hbigmem T).1 hT).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (M1)
    intro T hT C hC hφC
    obtain ⟨⟨y, rfl⟩, -⟩ := (hbigmem T).1 hT
    rw [hExOf]
    exact ha y C hC hφC
  · -- (M2), first part
    intro T hT x hx
    obtain ⟨⟨y, rfl⟩, -⟩ := (hbigmem T).1 hT
    rw [hExOf] at hx
    exact hb1 y x hx
  · -- (M2), second part
    intro T hT
    obtain ⟨⟨y, rfl⟩, -⟩ := (hbigmem T).1 hT
    rw [hExOf]
    exact hb2 y
  · -- (M3)
    intro x
    have hdisj' : ∀ T ∈ bigs.filter (fun T => x ∈ ExOf T),
        ∀ T₂ ∈ bigs.filter (fun T => x ∈ ExOf T), T ≠ T₂ → Disjoint T T₂ :=
      fun T hT T₂ hT₂ hne =>
        hbigdisj T (Finset.mem_filter.1 hT).1 T₂ (Finset.mem_filter.1 hT₂).1 hne
    have hsub : (bigs.filter (fun T => x ∈ ExOf T)).biUnion (fun T => T) ⊆
        univ.filter (fun y => x ∈ Ex₀ y) := by
      intro y hy
      obtain ⟨T, hT, hyT⟩ := Finset.mem_biUnion.1 hy
      rw [Finset.mem_filter] at hT
      obtain ⟨⟨y₀, rfl⟩, -⟩ := (hbigmem T).1 hT.1
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [(hp2 y₀ y hyT).2, ← hExOf y₀]
      exact hT.2
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj'] at h1
    have h2 : ∑ T ∈ bigs.filter (fun T => x ∈ ExOf T), (T.card : ℝ) ≤
        ((univ.filter (fun y => x ∈ Ex₀ y)).card : ℝ) := by exact_mod_cast h1
    exact h2.trans (hc x)
  · -- the sets `T'` are pairwise disjoint
    intro T hT T₂ hT₂ hne
    simp only [dif_pos hT, dif_pos hT₂]
    exact hT'disj ⟨T, hT⟩ ⟨T₂, hT₂⟩ (fun h => hne (congrArg Subtype.val h))
  · -- the sets `T'` cover everything
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    have hy : y ∈ univ.biUnion T'₀ := by
      rw [hT'union]
      exact Finset.mem_univ y
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hy
    exact ⟨k.1, k.2, by simpa [dif_pos k.2] using hk⟩
  · -- sizes
    intro T hT
    simp only [dif_pos hT]
    rw [hT'card ⟨T, hT⟩, hQcard ⟨T, hT⟩]
  · -- the sets of cells are pairwise disjoint
    intro T hT T₂ hT₂ hne
    simp only [dif_pos hT, dif_pos hT₂]
    exact hQdisj ⟨T, hT⟩ ⟨T₂, hT₂⟩ (fun h => hne (congrArg Subtype.val h))
  · -- the sets of cells cover everything
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    have hq : q ∈ univ.biUnion Q₀ := by
      rw [hQunion]
      exact Finset.mem_univ q
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hq
    exact ⟨k.1, k.2, by simpa [dif_pos k.2] using hk⟩
  · -- few vertices are lost
    intro T hT
    simp only [dif_pos hT]
    exact hloss ⟨T, hT⟩
  · -- few vertices are added
    intro T hT
    simp only [dif_pos hT]
    exact hgain ⟨T, hT⟩

end Regions

end Erdos1035Attempt

#print axioms Erdos1035Attempt.exists_regions
