import FormalConjectures.ErdosProblems.«1035»

/-!
# Theorem R: cells and closed neighbourhoods of the cube

This is a part of the assembly of Theorem R (`POLYNOMIAL_BOUND.md`). The places are the vertices
`Fin m → Bool` of the cube `Q_m`. The cell of a place consists of its first `b` coordinates.
-/

namespace Erdos1035Attempt

open Finset

section Cube

variable {m b : ℕ}

/-- The cell of a place: its first `b` coordinates. -/
def cellOf (hb : b ≤ m) (u : Fin m → Bool) : Fin b → Bool :=
  fun i => u (Fin.castLE hb i)

/-- The places of a cell. -/
def cellSet (hb : b ≤ m) (q : Fin b → Bool) : Finset (Fin m → Bool) :=
  univ.filter (fun u => cellOf hb u = q)

theorem mem_cellSet {hb : b ≤ m} {q : Fin b → Bool} {u : Fin m → Bool} :
    u ∈ cellSet hb q ↔ cellOf hb u = q := by
  simp [cellSet]

/-- Add `d` to the first `b` coordinates. -/
def xorCell (d : Fin b → Bool) (u : Fin m → Bool) : Fin m → Bool :=
  fun j => if h : (j : ℕ) < b then xor (u j) (d ⟨j, h⟩) else u j

theorem cellOf_xorCell (hb : b ≤ m) (d : Fin b → Bool) (u : Fin m → Bool) :
    cellOf hb (xorCell d u) = fun i => xor (cellOf hb u i) (d i) := by
  funext i
  have h : ((Fin.castLE hb i : Fin m) : ℕ) < b := by simp
  simp only [cellOf, xorCell, dif_pos h]
  rfl

theorem xorCell_xorCell (d : Fin b → Bool) (u : Fin m → Bool) :
    xorCell d (xorCell d u) = u := by
  funext j
  by_cases h : (j : ℕ) < b
  · simp only [xorCell, dif_pos h]
    cases u j <;> cases d ⟨j, h⟩ <;> rfl
  · simp only [xorCell, dif_neg h]

/-- Every cell has `2 ^ (m - b)` places. -/
theorem card_cellSet (hb : b ≤ m) (q : Fin b → Bool) : (cellSet hb q).card = 2 ^ (m - b) := by
  have heq : ∀ q' : Fin b → Bool, (cellSet hb q').card = (cellSet hb q).card := by
    intro q'
    refine Finset.card_bij' (fun u _ => xorCell (fun i => xor (q' i) (q i)) u)
      (fun u _ => xorCell (fun i => xor (q' i) (q i)) u) ?_ ?_ ?_ ?_
    · intro u hu
      rw [mem_cellSet] at hu ⊢
      rw [cellOf_xorCell, hu]
      funext i
      cases q' i <;> cases q i <;> rfl
    · intro u hu
      rw [mem_cellSet] at hu ⊢
      rw [cellOf_xorCell, hu]
      funext i
      cases q' i <;> cases q i <;> rfl
    · intro u _
      exact xorCell_xorCell _ u
    · intro u _
      exact xorCell_xorCell _ u
  have hsum : (univ : Finset (Fin m → Bool)).card =
      ∑ q' : Fin b → Bool, (cellSet hb q').card :=
    Finset.card_eq_sum_card_fiberwise (f := cellOf hb) (s := univ) (t := univ)
      (fun u _ => Finset.mem_coe.2 (Finset.mem_univ _))
  rw [Finset.sum_congr rfl (fun q' _ => heq q'), Finset.sum_const, Finset.card_univ,
    Finset.card_univ, smul_eq_mul] at hsum
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hsum
  have h2 : 2 ^ b * 2 ^ (m - b) = 2 ^ b * (cellSet hb q).card := by
    rw [← pow_add, Nat.add_sub_cancel' hb]
    exact hsum
  exact (Nat.eq_of_mul_eq_mul_left (by positivity) h2).symm

/-- Flip coordinate `i`. -/
def flipAt (i : Fin m) (u : Fin m → Bool) : Fin m → Bool :=
  Function.update u i (!u i)

theorem flipAt_ne (i : Fin m) (u : Fin m → Bool) : flipAt i u ≠ u := by
  intro h
  have h1 := congrFun h i
  simp [flipAt] at h1

theorem flipAt_injective_index (u : Fin m → Bool) :
    Function.Injective (fun i => flipAt i u) := by
  intro i j h
  by_contra hne
  have h1 := congrFun h i
  simp only [flipAt, Function.update_self, Function.update_of_ne hne] at h1
  cases hu : u i <;> simp [hu] at h1

/-- The closed neighbourhood of a place as a tuple: the place and its `m` neighbours. -/
def nbhdTuple (w : Fin m → Bool) : Fin (m + 1) → (Fin m → Bool) :=
  Fin.cons w (fun i => flipAt i w)

theorem nbhdTuple_injective (w : Fin m → Bool) : Function.Injective (nbhdTuple w) := by
  unfold nbhdTuple
  rw [Fin.cons_injective_iff]
  refine ⟨?_, flipAt_injective_index w⟩
  rintro ⟨i, hi⟩
  exact flipAt_ne i w hi

/-- The places of the closed neighbourhood of `w` are the places that differ from `w` in at
most one coordinate. -/
theorem exists_nbhdTuple_eq_iff (w a : Fin m → Bool) :
    (∃ j, nbhdTuple w j = a) ↔ (univ.filter (fun i => w i ≠ a i)).card ≤ 1 := by
  constructor
  · rintro ⟨j, rfl⟩
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [nbhdTuple]
    · have h : univ.filter (fun k => w k ≠ nbhdTuple w i.succ k) ⊆ {i} := by
        intro k hk
        rw [Finset.mem_filter] at hk
        rw [Finset.mem_singleton]
        by_contra hne
        apply hk.2
        simp [nbhdTuple, flipAt, Function.update_of_ne hne]
      exact (Finset.card_le_card h).trans (by simp)
  · intro h
    rcases Finset.eq_empty_or_nonempty (univ.filter (fun i => w i ≠ a i)) with he | ⟨i, hi⟩
    · refine ⟨0, ?_⟩
      funext k
      have hk : k ∉ univ.filter (fun i => w i ≠ a i) := by
        rw [he]
        exact Finset.notMem_empty k
      rw [Finset.mem_filter, not_and, not_not] at hk
      simpa [nbhdTuple] using hk (Finset.mem_univ k)
    · refine ⟨i.succ, ?_⟩
      have hone : ∀ k, k ∈ univ.filter (fun i => w i ≠ a i) → k = i :=
        fun k hk => Finset.card_le_one.1 h k hk i hi
      funext k
      simp only [nbhdTuple, Fin.cons_succ, flipAt]
      by_cases hki : k = i
      · subst hki
        rw [Function.update_self]
        have h1 := (Finset.mem_filter.1 hi).2
        cases hw : w k <;> cases ha : a k <;> simp_all
      · rw [Function.update_of_ne hki]
        by_contra hne
        exact hki (hone k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩))

/-- The cell of a neighbour differs from the cell of the place in at most one coordinate. -/
theorem card_cellOf_nbhdTuple_ne_le (hb : b ≤ m) (w : Fin m → Bool) (j : Fin (m + 1)) :
    (univ.filter (fun i => cellOf hb (nbhdTuple w j) i ≠ cellOf hb w i)).card ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [nbhdTuple]
  · refine Finset.card_le_one.2 fun k hk k' hk' => ?_
    rw [Finset.mem_filter] at hk hk'
    have h1 : Fin.castLE hb k = i := by
      by_contra hne
      apply hk.2
      simp [nbhdTuple, cellOf, flipAt, Function.update_of_ne hne]
    have h2 : Fin.castLE hb k' = i := by
      by_contra hne
      apply hk'.2
      simp [nbhdTuple, cellOf, flipAt, Function.update_of_ne hne]
    have h3 := congrArg Fin.val (h1.trans h2.symm)
    exact Fin.ext (by simpa using h3)

/-- The cells that differ from a cell of `Q` in at most one coordinate. -/
def nearCells (Q : Finset (Fin b → Bool)) : Finset (Fin b → Bool) :=
  univ.filter (fun q => ∃ q' ∈ Q, (univ.filter (fun i => q i ≠ q' i)).card ≤ 1)

theorem mem_nearCells {Q : Finset (Fin b → Bool)} {q : Fin b → Bool} :
    q ∈ nearCells Q ↔ ∃ q' ∈ Q, (univ.filter (fun i => q i ≠ q' i)).card ≤ 1 := by
  simp [nearCells]

theorem subset_nearCells (Q : Finset (Fin b → Bool)) : Q ⊆ nearCells Q := by
  intro q hq
  rw [mem_nearCells]
  exact ⟨q, hq, by simp⟩

/-- A cell is near at most `b + 1` cells. -/
theorem card_near_le (q : Fin b → Bool) :
    (univ.filter (fun q' : Fin b → Bool =>
      (univ.filter (fun i => q i ≠ q' i)).card ≤ 1)).card ≤ b + 1 := by
  have hsub : univ.filter (fun q' : Fin b → Bool =>
      (univ.filter (fun i => q i ≠ q' i)).card ≤ 1) ⊆ univ.image (nbhdTuple q) := by
    intro q' hq'
    rw [Finset.mem_filter] at hq'
    obtain ⟨j, hj⟩ := (exists_nbhdTuple_eq_iff q q').2 hq'.2
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
  calc (univ.filter (fun q' : Fin b → Bool =>
        (univ.filter (fun i => q i ≠ q' i)).card ≤ 1)).card
      ≤ (univ.image (nbhdTuple q)).card := Finset.card_le_card hsub
    _ ≤ (univ : Finset (Fin (b + 1))).card := Finset.card_image_le
    _ = b + 1 := by simp

theorem card_nearCells_le (Q : Finset (Fin b → Bool)) :
    (nearCells Q).card ≤ (b + 1) * Q.card := by
  have hsub : nearCells Q ⊆ Q.biUnion (fun q' => univ.filter (fun q : Fin b → Bool =>
      (univ.filter (fun i => q' i ≠ q i)).card ≤ 1)) := by
    intro q hq
    obtain ⟨q', hq', hd⟩ := mem_nearCells.1 hq
    refine Finset.mem_biUnion.2 ⟨q', hq', Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    have heq : univ.filter (fun i => q' i ≠ q i) = univ.filter (fun i => q i ≠ q' i) :=
      Finset.filter_congr fun i _ => ne_comm
    rw [heq]
    exact hd
  calc (nearCells Q).card ≤ ∑ q' ∈ Q, (univ.filter (fun q : Fin b → Bool =>
        (univ.filter (fun i => q' i ≠ q i)).card ≤ 1)).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _q' ∈ Q, (b + 1) := Finset.sum_le_sum fun q' _ => card_near_le q'
    _ = (b + 1) * Q.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

end Cube

end Erdos1035Attempt

#print axioms Erdos1035Attempt.card_cellSet
#print axioms Erdos1035Attempt.exists_nbhdTuple_eq_iff
#print axioms Erdos1035Attempt.card_cellOf_nbhdTuple_ne_le
#print axioms Erdos1035Attempt.card_nearCells_le
