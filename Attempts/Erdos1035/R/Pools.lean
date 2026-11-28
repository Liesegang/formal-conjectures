import E1035.Decomposition
import E1035.Switching
import E1035.Sampling
import E1035.Cube

/-!
# Theorem R, Step 3: pools

This is a part of the assembly of Theorem R (`POLYNOMIAL_BOUND.md`). It is not checked on its
own: it imports files of this folder that are compiled separately. See `README.md`.
-/

namespace Erdos1035Attempt

open Finset

section Pools

theorem filter_mem_colSet {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (H : Finset (X × Y)) (x : X) (C : Finset Y) :
    C.filter (fun y => x ∈ colSet H y) = rowSet H x ∩ C := by
  ext y
  simp [rowSet, colSet, and_comm]

/-- **Step 3 (Claims 3 and 4).** There is a bijection `F` from the places to the vertices of
`X` such that the pools `F(Cell q)` avoid the exceptional sets of the nearby parts, every
neighbourhood `D(y)` meets every pool in fewer than `z₁` vertices, and for every big part `T`,
every cell `q` near `T` and every large `C ⊆ T`, fewer than `κ s` vertices of the pool of `q`
are adjacent to more than the proportion `η₂` of `C`. -/
theorem exists_pools (m b a₀ z₁ z₂ : ℕ) (hb : b ≤ m) (hm : 2 ≤ m)
    (H : Finset (Fin (2 ^ m) × Fin (2 ^ m)))
    (bigs : Finset (Finset (Fin (2 ^ m))))
    (Ex T' : Finset (Fin (2 ^ m)) → Finset (Fin (2 ^ m)))
    (Q : Finset (Fin (2 ^ m)) → Finset (Fin b → Bool))
    (δ η₂ κ κ' φ ε E₀ E₁ : ℝ)
    (hη₂ : 0 < η₂) (hκ : 0 < κ) (hκ' : 0 ≤ κ') (hε : 0 ≤ ε) (hE₀ : 0 ≤ E₀)
    (hbigdisj : ∀ T ∈ bigs, ∀ T₂ ∈ bigs, T ≠ T₂ → Disjoint T T₂)
    (hbigne : ∀ T ∈ bigs, T.Nonempty)
    (hM1 : ∀ T ∈ bigs, ∀ C ⊆ T, η₂ * φ / 2 * T.card ≤ C.card →
      ((univ.filter (fun x => x ∉ Ex T ∧
        η₂ / 16 * C.card < ((rowSet H x ∩ C).card : ℝ))).card : ℝ) < κ' * 2 ^ m)
    (hExcard : ∀ T ∈ bigs, ((Ex T).card : ℝ) ≤ E₀)
    (hM3 : ∀ x, ∑ T ∈ bigs.filter (fun T => x ∈ Ex T), (T.card : ℝ) ≤ E₁)
    (hQdisj : ∀ T ∈ bigs, ∀ T₂ ∈ bigs, T ≠ T₂ → Disjoint (Q T) (Q T₂))
    (hT'card : ∀ T ∈ bigs, (T' T).card = (Q T).card * 2 ^ (m - b))
    (hT'size : ∀ T ∈ bigs, ((T' T).card : ℝ) ≤ (1 + ε) * T.card)
    (hdegY : ∀ y, ((colSet H y).card : ℝ) ≤ δ * 2 ^ m)
    (hF3a : ((b : ℝ) + 1) * E₀ ≤ 2 ^ m / 4)
    (hF3b : ((b : ℝ) + 1) * ((1 + ε) * E₁) ≤ 2 ^ m / 4)
    (hz1a : 8.2 * δ * 2 ^ (m - b) ≤ z₁) (hz1b : 50 * z₁ ≤ 2 ^ m)
    (hz2a : 8.2 * κ' * 2 ^ (m - b) ≤ z₂) (hz2b : 50 * z₂ ≤ 2 ^ m)
    (hz2c : ∀ c : ℕ, c < z₂ → (c : ℝ) < η₂ / 16 * κ * 2 ^ (m - b))
    (hsum : (2 : ℝ) ^ m * 2 ^ b * (1 / 2) ^ (z₁ / 2) +
      2 ^ m * 2 ^ b * (2 ^ m) ^ a₀ * (1 / 2) ^ (z₂ / 2) < 1)
    (hsample : (2 : ℝ) ^ m * Real.exp (-(η₂ * a₀) / 24) < 1) :
    ∃ F : (Fin m → Bool) ≃ Fin (2 ^ m),
      (∀ u, ∀ T ∈ bigs, cellOf hb u ∈ nearCells (Q T) → F u ∉ Ex T) ∧
      (∀ y q, (colSet H y ∩ (cellSet hb q).image F).card < z₁) ∧
      (∀ T ∈ bigs, ∀ q ∈ nearCells (Q T), ∀ C ⊆ T, φ * T.card ≤ C.card →
        ((((cellSet hb q).image F).filter
          (fun x => η₂ * C.card < ((rowSet H x ∩ C).card : ℝ))).card : ℝ) <
          κ * 2 ^ (m - b)) := by
  classical
  have hcardU : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
  have hcardV : Fintype.card (Fin (2 ^ m)) = 2 ^ m := Fintype.card_fin _
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have h4 : 4 * 2 ^ (m - 2) = 2 ^ m := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.add_sub_cancel' hm]
  have h4' : (4 : ℝ) * 2 ^ (m - 2) = 2 ^ m := by exact_mod_cast h4
  -- the number of big parts near a cell
  have hnearcount : ∀ q : Fin b → Bool,
      (bigs.filter (fun T => q ∈ nearCells (Q T))).card ≤ b + 1 := by
    intro q
    have hex : ∀ T ∈ bigs.filter (fun T => q ∈ nearCells (Q T)),
        ∃ q' ∈ Q T, (univ.filter (fun i => q i ≠ q' i)).card ≤ 1 :=
      fun T hT => mem_nearCells.1 (Finset.mem_filter.1 hT).2
    choose! g hg using hex
    have hinj : Set.InjOn g (bigs.filter (fun T => q ∈ nearCells (Q T)) : Set _) := by
      intro T hT T₂ hT₂ heq
      by_contra hne
      have hT' := Finset.mem_coe.1 hT
      have hT₂' := Finset.mem_coe.1 hT₂
      have hd := hQdisj T (Finset.mem_filter.1 hT').1 T₂ (Finset.mem_filter.1 hT₂').1 hne
      exact (Finset.disjoint_left.1 hd) (hg T hT').1 (heq ▸ (hg T₂ hT₂').1)
    have hmaps : Set.MapsTo g (bigs.filter (fun T => q ∈ nearCells (Q T)) : Set _)
        (univ.filter (fun q' : Fin b → Bool =>
          (univ.filter (fun i => q i ≠ q' i)).card ≤ 1) : Set _) := by
      intro T hT
      exact Finset.mem_coe.2 (Finset.mem_filter.2
        ⟨Finset.mem_univ _, (hg T (Finset.mem_coe.1 hT)).2⟩)
    exact (Finset.card_le_card_of_injOn g hmaps hinj).trans (card_near_le q)
  -- the bipartite graph: a place is joined to the vertices that are not exceptional nearby
  have hbad1 : ∀ u : Fin m → Bool, (univ.filter (fun x : Fin (2 ^ m) =>
      ¬ ∀ T ∈ bigs, cellOf hb u ∈ nearCells (Q T) → x ∉ Ex T)).card ≤ 2 ^ (m - 2) := by
    intro u
    have hsub : univ.filter (fun x : Fin (2 ^ m) =>
        ¬ ∀ T ∈ bigs, cellOf hb u ∈ nearCells (Q T) → x ∉ Ex T) ⊆
        (bigs.filter (fun T => cellOf hb u ∈ nearCells (Q T))).biUnion Ex := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have h1 := hx.2
      simp only [not_forall, not_not] at h1
      obtain ⟨T, hT, hnear, hxT⟩ := h1
      exact Finset.mem_biUnion.2 ⟨T, Finset.mem_filter.2 ⟨hT, hnear⟩, hxT⟩
    have h1 : ((univ.filter (fun x : Fin (2 ^ m) =>
        ¬ ∀ T ∈ bigs, cellOf hb u ∈ nearCells (Q T) → x ∉ Ex T)).card : ℝ) ≤ 2 ^ m / 4 := by
      calc ((univ.filter (fun x : Fin (2 ^ m) =>
            ¬ ∀ T ∈ bigs, cellOf hb u ∈ nearCells (Q T) → x ∉ Ex T)).card : ℝ)
          ≤ ∑ T ∈ bigs.filter (fun T => cellOf hb u ∈ nearCells (Q T)), ((Ex T).card : ℝ) := by
            exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _T ∈ bigs.filter (fun T => cellOf hb u ∈ nearCells (Q T)), E₀ :=
            Finset.sum_le_sum fun T hT => hExcard T (Finset.mem_filter.1 hT).1
        _ = ((bigs.filter (fun T => cellOf hb u ∈ nearCells (Q T))).card : ℝ) * E₀ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((b : ℝ) + 1) * E₀ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hnearcount (cellOf hb u)) hE₀
        _ ≤ 2 ^ m / 4 := hF3a
    have h2 : ((univ.filter (fun x : Fin (2 ^ m) =>
        ¬ ∀ T ∈ bigs, cellOf hb u ∈ nearCells (Q T) → x ∉ Ex T)).card : ℝ) ≤
        ((2 ^ (m - 2) : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h2
  have hbad2 : ∀ x : Fin (2 ^ m), (univ.filter (fun u : Fin m → Bool =>
      ¬ ∀ T ∈ bigs, cellOf hb u ∈ nearCells (Q T) → x ∉ Ex T)).card ≤ 2 ^ (m - 2) := by
    intro x
    have hsub : univ.filter (fun u : Fin m → Bool =>
        ¬ ∀ T ∈ bigs, cellOf hb u ∈ nearCells (Q T) → x ∉ Ex T) ⊆
        (bigs.filter (fun T => x ∈ Ex T)).biUnion
          (fun T => (nearCells (Q T)).biUnion (cellSet hb)) := by
      intro u hu
      rw [Finset.mem_filter] at hu
      have h1 := hu.2
      simp only [not_forall, not_not] at h1
      obtain ⟨T, hT, hnear, hxT⟩ := h1
      exact Finset.mem_biUnion.2 ⟨T, Finset.mem_filter.2 ⟨hT, hxT⟩,
        Finset.mem_biUnion.2 ⟨cellOf hb u, hnear, mem_cellSet.2 rfl⟩⟩
    have hone : ∀ T ∈ bigs, (((nearCells (Q T)).biUnion (cellSet hb)).card : ℝ) ≤
        ((b : ℝ) + 1) * ((1 + ε) * T.card) := by
      intro T hT
      have h1 : ((nearCells (Q T)).biUnion (cellSet hb)).card ≤
          (b + 1) * (Q T).card * 2 ^ (m - b) := by
        calc ((nearCells (Q T)).biUnion (cellSet hb)).card
            ≤ ∑ q ∈ nearCells (Q T), (cellSet hb q).card := Finset.card_biUnion_le
          _ = (nearCells (Q T)).card * 2 ^ (m - b) := by
              rw [Finset.sum_congr rfl (fun q _ => card_cellSet hb q), Finset.sum_const,
                smul_eq_mul]
          _ ≤ (b + 1) * (Q T).card * 2 ^ (m - b) :=
              Nat.mul_le_mul_right _ (card_nearCells_le (Q T))
      have h2 : (((nearCells (Q T)).biUnion (cellSet hb)).card : ℝ) ≤
          ((b : ℝ) + 1) * ((T' T).card : ℝ) := by
        have h3 : ((b + 1) * (Q T).card * 2 ^ (m - b) : ℕ) = (b + 1) * (T' T).card := by
          rw [hT'card T hT]
          ring
        rw [h3] at h1
        exact_mod_cast h1
      exact h2.trans (mul_le_mul_of_nonneg_left (hT'size T hT) (by positivity))
    have h1 : ((univ.filter (fun u : Fin m → Bool =>
        ¬ ∀ T ∈ bigs, cellOf hb u ∈ nearCells (Q T) → x ∉ Ex T)).card : ℝ) ≤ 2 ^ m / 4 := by
      calc ((univ.filter (fun u : Fin m → Bool =>
            ¬ ∀ T ∈ bigs, cellOf hb u ∈ nearCells (Q T) → x ∉ Ex T)).card : ℝ)
          ≤ ∑ T ∈ bigs.filter (fun T => x ∈ Ex T),
              (((nearCells (Q T)).biUnion (cellSet hb)).card : ℝ) := by
            exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ T ∈ bigs.filter (fun T => x ∈ Ex T), ((b : ℝ) + 1) * ((1 + ε) * T.card) :=
            Finset.sum_le_sum fun T hT => hone T (Finset.mem_filter.1 hT).1
        _ = ((b : ℝ) + 1) * ((1 + ε) *
              ∑ T ∈ bigs.filter (fun T => x ∈ Ex T), (T.card : ℝ)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
        _ ≤ ((b : ℝ) + 1) * ((1 + ε) * E₁) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM3 x) (by positivity))
              (by positivity)
        _ ≤ 2 ^ m / 4 := hF3b
    have h2 : ((univ.filter (fun u : Fin m → Bool =>
        ¬ ∀ T ∈ bigs, cellOf hb u ∈ nearCells (Q T) → x ∉ Ex T)).card : ℝ) ≤
        ((2 ^ (m - 2) : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h2
  have hU : ∀ u : Fin m → Bool, 3 * 2 ^ (m - 2) ≤ (univ.filter (fun x : Fin (2 ^ m) =>
      ∀ T ∈ bigs, cellOf hb u ∈ nearCells (Q T) → x ∉ Ex T)).card := by
    intro u
    have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 ^ m))))
      (fun x => ∀ T ∈ bigs, cellOf hb u ∈ nearCells (Q T) → x ∉ Ex T)
    rw [Finset.card_univ, hcardV] at h1
    have h2 := hbad1 u
    omega
  have hX : ∀ x : Fin (2 ^ m), 3 * 2 ^ (m - 2) ≤ (univ.filter (fun u : Fin m → Bool =>
      ∀ T ∈ bigs, cellOf hb u ∈ nearCells (Q T) → x ∉ Ex T)).card := by
    intro x
    have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m → Bool)))
      (fun u => ∀ T ∈ bigs, cellOf hb u ∈ nearCells (Q T) → x ∉ Ex T)
    rw [Finset.card_univ, hcardU] at h1
    have h2 := hbad2 x
    omega
  -- the number of big parts
  have hbigscard : (bigs.card : ℝ) ≤ 2 ^ m := by
    have h1 : bigs.card ≤ (bigs.biUnion (fun T => T)).card := by
      rw [Finset.card_biUnion hbigdisj]
      calc bigs.card = ∑ _T ∈ bigs, 1 := by simp
        _ ≤ ∑ T ∈ bigs, T.card := Finset.sum_le_sum fun T hT => (hbigne T hT).card_pos
    have h2 := h1.trans (Finset.card_le_univ _)
    rw [hcardV] at h2
    exact_mod_cast h2
  -- the conditions on the pools
  obtain ⟨F, hFA, hFpool⟩ := exists_matching_avoiding_pools
    (κ := (Fin (2 ^ m) × (Fin b → Bool)) ⊕ (bigs × (Fin b → Bool) × (Fin a₀ → Fin (2 ^ m))))
    (fun (u : Fin m → Bool) (x : Fin (2 ^ m)) =>
      ∀ T ∈ bigs, cellOf hb u ∈ nearCells (Q T) → x ∉ Ex T)
    (3 * 2 ^ (m - 2)) hU hX (hcardU.trans hcardV.symm) (by rw [hcardU]; omega)
    (fun k => Sum.elim (fun p => cellSet hb p.2) (fun p => cellSet hb p.2.1) k)
    (fun k => Sum.elim (fun p => colSet H p.1)
      (fun p => if p.2.1 ∈ nearCells (Q p.1.1) ∧ η₂ * φ / 2 * (p.1.1.card : ℝ) ≤
          (((p.1.1 : Finset (Fin (2 ^ m))).filter
            (fun y => η₂ / 4 * a₀ ≤ (hits (colSet H y) p.2.2 : ℝ))).card : ℝ)
        then univ.filter (fun x => x ∉ Ex p.1.1 ∧
          η₂ / 16 * (((p.1.1 : Finset (Fin (2 ^ m))).filter
            (fun y => η₂ / 4 * a₀ ≤ (hits (colSet H y) p.2.2 : ℝ))).card : ℝ) <
          ((rowSet H x ∩ (p.1.1 : Finset (Fin (2 ^ m))).filter
            (fun y => η₂ / 4 * a₀ ≤ (hits (colSet H y) p.2.2 : ℝ))).card : ℝ))
        else ∅) k)
    (fun k => Sum.elim (fun _ => z₁) (fun _ => z₂) k)
    (fun k => Sum.elim (fun _ => δ) (fun _ => κ') k)
    (by
      rintro (p | p)
      · simp only [Sum.elim_inl]
        rw [hcardU]
        push_cast
        exact hdegY p.1
      · simp only [Sum.elim_inr]
        rw [hcardU]
        push_cast
        split_ifs with hcond
        · exact (hM1 p.1.1 p.1.2 _ (Finset.filter_subset _ _) hcond.2).le
        · simp only [Finset.card_empty, Nat.cast_zero]
          positivity)
    (by
      rintro (p | p)
      · simp only [Sum.elim_inl]
        rw [card_cellSet]
        push_cast
        exact hz1a
      · simp only [Sum.elim_inr]
        rw [card_cellSet]
        push_cast
        exact hz2a)
    (by
      rintro (p | p)
      · simp only [Sum.elim_inl]
        rw [hcardU]
        exact hz1b
      · simp only [Sum.elim_inr]
        rw [hcardU]
        exact hz2b)
    (by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Fintype.card_bool,
        Finset.prod_const, Fintype.card_coe]
      have h1 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (z₂ / 2) := by positivity
      have h2 : ((bigs.card * (2 ^ b * (2 ^ m) ^ a₀) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (z₂ / 2) ≤
          2 ^ m * 2 ^ b * (2 ^ m) ^ a₀ * (1 / 2 : ℝ) ^ (z₂ / 2) := by
        push_cast
        have h3 : (bigs.card : ℝ) * (2 ^ b * (2 ^ m) ^ a₀) ≤ 2 ^ m * (2 ^ b * (2 ^ m) ^ a₀) :=
          mul_le_mul_of_nonneg_right hbigscard (by positivity)
        nlinarith
      have h4 : ((2 ^ m * 2 ^ b : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (z₁ / 2) =
          2 ^ m * 2 ^ b * (1 / 2 : ℝ) ^ (z₁ / 2) := by push_cast; ring
      linarith)
  refine ⟨F, hFA, ?_, ?_⟩
  · -- (P1)
    intro y q
    exact hFpool (Sum.inl (y, q))
  · -- Claim 4
    intro T hT q hq C hC hφC
    by_contra hcon
    rw [not_lt] at hcon
    have hspos : (0 : ℝ) < 2 ^ (m - b) := by positivity
    have hκs : (0 : ℝ) < κ * 2 ^ (m - b) := mul_pos hκ hspos
    have hne : (((cellSet hb q).image F).filter
        (fun x => η₂ * C.card < ((rowSet H x ∩ C).card : ℝ))).Nonempty := by
      rw [← Finset.card_pos]
      have h1 : (0 : ℝ) < ((((cellSet hb q).image F).filter
          (fun x => η₂ * C.card < ((rowSet H x ∩ C).card : ℝ))).card : ℝ) :=
        lt_of_lt_of_le hκs hcon
      exact_mod_cast h1
    have hTcard : (T.card : ℝ) ≤ 2 ^ m := by
      have h1 := Finset.card_le_univ T
      rw [hcardV] at h1
      exact_mod_cast h1
    have hsum' : (T.card : ℝ) * Real.exp (-(η₂ * a₀) / 24) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hTcard (Real.exp_pos _).le) hsample
    obtain ⟨τ, hτ𝒜, hC₀big, hcount⟩ := exists_sample_dense
      (((cellSet hb q).image F).filter (fun x => η₂ * C.card < ((rowSet H x ∩ C).card : ℝ)))
      hne T C hC (fun y => colSet H y) η₂ hη₂ a₀ hsum'
      (fun x hx => by
        rw [filter_mem_colSet]
        exact (Finset.mem_filter.1 hx).2)
    -- the condition of the pool bound for `(T, q, τ)`
    have hcond : q ∈ nearCells (Q T) ∧ η₂ * φ / 2 * (T.card : ℝ) ≤
        ((T.filter (fun y => η₂ / 4 * a₀ ≤ (hits (colSet H y) τ : ℝ))).card : ℝ) := by
      refine ⟨hq, ?_⟩
      have h1 : η₂ * φ / 2 * (T.card : ℝ) ≤ η₂ / 2 * C.card := by
        have := mul_le_mul_of_nonneg_left hφC (show (0 : ℝ) ≤ η₂ / 2 by positivity)
        linarith
      linarith
    have hpool := hFpool (Sum.inr (⟨T, hT⟩, q, τ))
    simp only [Sum.elim_inr, if_pos hcond] at hpool
    -- the vertices that the sample finds lie in the set of the pool bound
    have hsub : (((cellSet hb q).image F).filter
        (fun x => η₂ * C.card < ((rowSet H x ∩ C).card : ℝ))).filter (fun x =>
          η₂ / 16 * ((T.filter (fun y => η₂ / 4 * a₀ ≤ (hits (colSet H y) τ : ℝ))).card : ℝ) <
          (((T.filter (fun y => η₂ / 4 * a₀ ≤ (hits (colSet H y) τ : ℝ))).filter
            (fun y => x ∈ colSet H y)).card : ℝ)) ⊆
        univ.filter (fun x => x ∉ Ex T ∧
          η₂ / 16 * ((T.filter (fun y => η₂ / 4 * a₀ ≤ (hits (colSet H y) τ : ℝ))).card : ℝ) <
          ((rowSet H x ∩ T.filter
            (fun y => η₂ / 4 * a₀ ≤ (hits (colSet H y) τ : ℝ))).card : ℝ)) ∩
          (cellSet hb q).image F := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_filter] at hx
      obtain ⟨⟨hxpool, -⟩, hxdense⟩ := hx
      rw [Finset.mem_inter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_, ?_⟩, hxpool⟩
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hxpool
        rw [mem_cellSet] at hu
        exact hFA u T hT (by rw [hu]; exact hq)
      · rw [filter_mem_colSet] at hxdense
        exact hxdense
    have h1 := (Finset.card_le_card hsub).trans_lt hpool
    have h2 := hz2c _ h1
    have h3 : η₂ / 16 * (κ * 2 ^ (m - b)) ≤ η₂ / 16 * ((((cellSet hb q).image F).filter
        (fun x => η₂ * C.card < ((rowSet H x ∩ C).card : ℝ))).card : ℝ) :=
      mul_le_mul_of_nonneg_left hcon (by positivity)
    linarith

end Pools

end Erdos1035Attempt

#print axioms Erdos1035Attempt.exists_pools
