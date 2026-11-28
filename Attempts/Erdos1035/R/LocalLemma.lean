import E1035.BadEvents

/-!
# Theorem R, Step 6: the local lemma for the labellings

This is a part of the assembly of Theorem R (`POLYNOMIAL_BOUND.md`). It is not checked on its
own: it imports files of this folder that are compiled separately. See `README.md`.

There are two kinds of bad events: an event for every place, which depends on the labels of the
closed neighbourhood of the place, and an event for every part, which depends on the labels of
the places in the cells near the part. The theorem `exists_labelling_avoiding` gives a labelling
that avoids all of them. It applies the local lemma of `ColoredBijections.lean`
(`exists_coloredBij_avoiding_events`) with the weights of Step 6.
-/

namespace Erdos1035Attempt

open Finset

section Neighbourhoods

variable {m b : ℕ}

/-- The closed neighbourhood of a place. -/
def nbhd (w : Fin m → Bool) : Finset (Fin m → Bool) :=
  univ.image (nbhdTuple w)

theorem mem_nbhd {w a : Fin m → Bool} : a ∈ nbhd w ↔ ∃ j, nbhdTuple w j = a := by
  simp [nbhd]

theorem mem_nbhd_comm {w a : Fin m → Bool} : a ∈ nbhd w ↔ w ∈ nbhd a := by
  rw [mem_nbhd, mem_nbhd]
  exact exists_nbhdTuple_eq_comm w a

theorem card_nbhd_le (w : Fin m → Bool) : (nbhd w).card ≤ m + 1 :=
  Finset.card_image_le.trans (by simp)

/-- At most `(m + 1) ^ 2` closed neighbourhoods meet a closed neighbourhood. -/
theorem card_filter_nbhd_inter_le (w : Fin m → Bool) :
    (univ.filter (fun w' => (nbhd w ∩ nbhd w').Nonempty)).card ≤ (m + 1) * (m + 1) := by
  have hsub : univ.filter (fun w' => (nbhd w ∩ nbhd w').Nonempty) ⊆ (nbhd w).biUnion nbhd := by
    intro w' hw'
    obtain ⟨u, hu⟩ := (Finset.mem_filter.1 hw').2
    rw [Finset.mem_inter] at hu
    exact Finset.mem_biUnion.2 ⟨u, hu.1, mem_nbhd_comm.1 hu.2⟩
  calc (univ.filter (fun w' => (nbhd w ∩ nbhd w').Nonempty)).card
      ≤ ((nbhd w).biUnion nbhd).card := Finset.card_le_card hsub
    _ ≤ ∑ u ∈ nbhd w, (nbhd u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ nbhd w, (m + 1) := Finset.sum_le_sum fun u _ => card_nbhd_le u
    _ = (nbhd w).card * (m + 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_right _ (card_nbhd_le w)

/-- For a fixed index `j`, different places have different `j`-th neighbours. -/
theorem nbhdTuple_left_injective (j : Fin (m + 1)) :
    Function.Injective (fun w : Fin m → Bool => nbhdTuple w j) := by
  intro w₁ w₂
  refine Fin.cases ?_ (fun i => ?_) j
  · intro h
    simpa [nbhdTuple] using h
  · intro h
    have h' : flipAt i w₁ = flipAt i w₂ := by simpa [nbhdTuple] using h
    funext k
    have hk := congrFun h' k
    by_cases hki : k = i
    · subst hki
      simp only [flipAt, Function.update_self] at hk
      cases h1 : w₁ k <;> cases h2 : w₂ k <;> simp_all
    · simpa [flipAt, Function.update_of_ne hki] using hk

/-- A labelling maps at most one place to a given vertex. -/
theorem sum_card_filter_apply_eq_le (L : Finset ((Fin m → Bool) ≃ Fin (2 ^ m)))
    (g : (Fin m → Bool) → (Fin m → Bool)) (hg : Function.Injective g) (x : Fin (2 ^ m)) :
    ∑ w' : Fin m → Bool, (L.filter (fun σ => σ (g w') = x)).card ≤ L.card := by
  have hdisj : ∀ w₁ ∈ (univ : Finset (Fin m → Bool)), ∀ w₂ ∈ (univ : Finset (Fin m → Bool)),
      w₁ ≠ w₂ → Disjoint (L.filter (fun σ => σ (g w₁) = x)) (L.filter (fun σ => σ (g w₂) = x)) := by
    intro w₁ _ w₂ _ hne
    rw [Finset.disjoint_left]
    intro σ h1 h2
    have e1 := (Finset.mem_filter.1 h1).2
    have e2 := (Finset.mem_filter.1 h2).2
    exact hne (hg (σ.injective (e1.trans e2.symm)))
  rw [← Finset.card_biUnion hdisj]
  refine Finset.card_le_card fun σ hσ => ?_
  obtain ⟨w', _, hw'⟩ := Finset.mem_biUnion.1 hσ
  exact (Finset.mem_filter.1 hw').1

/-- A cell is near the cells of at most `b + 1` sets of a disjoint family. -/
theorem card_filter_mem_nearCells_le {κ : Type*} [Fintype κ] (Qk : κ → Finset (Fin b → Bool))
    (hQdisj : ∀ k k', k ≠ k' → Disjoint (Qk k) (Qk k')) (q : Fin b → Bool) :
    (univ.filter (fun k => q ∈ nearCells (Qk k))).card ≤ b + 1 := by
  have hex : ∀ k ∈ univ.filter (fun k => q ∈ nearCells (Qk k)),
      ∃ q' ∈ Qk k, (univ.filter (fun i => q i ≠ q' i)).card ≤ 1 :=
    fun k hk => mem_nearCells.1 (Finset.mem_filter.1 hk).2
  choose! g hg using hex
  have hinj : Set.InjOn g (univ.filter (fun k => q ∈ nearCells (Qk k)) : Set _) := by
    intro k hk k₂ hk₂ heq
    by_contra hne
    have hd := hQdisj k k₂ hne
    exact (Finset.disjoint_left.1 hd) (hg k (Finset.mem_coe.1 hk)).1
      (heq ▸ (hg k₂ (Finset.mem_coe.1 hk₂)).1)
  have hmaps : Set.MapsTo g (univ.filter (fun k => q ∈ nearCells (Qk k)) : Set _)
      (univ.filter (fun q' : Fin b → Bool =>
        (univ.filter (fun i => q i ≠ q' i)).card ≤ 1) : Set _) := by
    intro k hk
    exact Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨Finset.mem_univ _, (hg k (Finset.mem_coe.1 hk)).2⟩)
  exact (Finset.card_le_card_of_injOn g hmaps hinj).trans (card_near_le q)

/-- The cells of a closed neighbourhood are near the cells of at most `(b + 1) ^ 2` sets of a
disjoint family. -/
theorem card_filter_exists_nbhd_near_le {κ : Type*} [Fintype κ] [DecidableEq κ] (hb : b ≤ m)
    (Qk : κ → Finset (Fin b → Bool)) (hQdisj : ∀ k k', k ≠ k' → Disjoint (Qk k) (Qk k'))
    (w : Fin m → Bool) :
    (univ.filter (fun k => ∃ j, cellOf hb (nbhdTuple w j) ∈ nearCells (Qk k))).card ≤
      (b + 1) * (b + 1) := by
  have hsub : univ.filter (fun k => ∃ j, cellOf hb (nbhdTuple w j) ∈ nearCells (Qk k)) ⊆
      (univ.filter (fun q' : Fin b → Bool =>
        (univ.filter (fun i => cellOf hb w i ≠ q' i)).card ≤ 1)).biUnion
        (fun q => univ.filter (fun k => q ∈ nearCells (Qk k))) := by
    intro k hk
    obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hk).2
    refine Finset.mem_biUnion.2 ⟨cellOf hb (nbhdTuple w j),
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
    have h := card_cellOf_nbhdTuple_ne_le hb w j
    have heq : univ.filter (fun i => cellOf hb w i ≠ cellOf hb (nbhdTuple w j) i) =
        univ.filter (fun i => cellOf hb (nbhdTuple w j) i ≠ cellOf hb w i) :=
      Finset.filter_congr fun i _ => ne_comm
    rw [heq]
    exact h
  calc (univ.filter (fun k => ∃ j, cellOf hb (nbhdTuple w j) ∈ nearCells (Qk k))).card
      ≤ ((univ.filter (fun q' : Fin b → Bool =>
          (univ.filter (fun i => cellOf hb w i ≠ q' i)).card ≤ 1)).biUnion
          (fun q => univ.filter (fun k => q ∈ nearCells (Qk k)))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ q ∈ univ.filter (fun q' : Fin b → Bool =>
          (univ.filter (fun i => cellOf hb w i ≠ q' i)).card ≤ 1),
          (univ.filter (fun k => q ∈ nearCells (Qk k))).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ univ.filter (fun q' : Fin b → Bool =>
          (univ.filter (fun i => cellOf hb w i ≠ q' i)).card ≤ 1), (b + 1) :=
        Finset.sum_le_sum fun q _ => card_filter_mem_nearCells_le Qk hQdisj q
    _ = (univ.filter (fun q' : Fin b → Bool =>
          (univ.filter (fun i => cellOf hb w i ≠ q' i)).card ≤ 1)).card * (b + 1) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (b + 1) * (b + 1) := Nat.mul_le_mul_right _ (card_near_le (cellOf hb w))

/-- The places with a neighbour in a cell near `Q` lie in at most `(b + 1) ^ 2 |Q|` cells. -/
theorem card_filter_exists_cell_near_le (hb : b ≤ m) (Q : Finset (Fin b → Bool)) :
    (univ.filter (fun w' : Fin m → Bool =>
      ∃ j, cellOf hb (nbhdTuple w' j) ∈ nearCells Q)).card ≤
      (b + 1) * (b + 1) * (region hb Q).card := by
  have hsub : univ.filter (fun w' : Fin m → Bool =>
      ∃ j, cellOf hb (nbhdTuple w' j) ∈ nearCells Q) ⊆ region hb (nearCells (nearCells Q)) := by
    intro w' hw'
    obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hw').2
    refine mem_region.2 (mem_nearCells.2 ⟨cellOf hb (nbhdTuple w' j), hj, ?_⟩)
    have h := card_cellOf_nbhdTuple_ne_le hb w' j
    have heq : univ.filter (fun i => cellOf hb w' i ≠ cellOf hb (nbhdTuple w' j) i) =
        univ.filter (fun i => cellOf hb (nbhdTuple w' j) i ≠ cellOf hb w' i) :=
      Finset.filter_congr fun i _ => ne_comm
    rw [heq]
    exact h
  refine (Finset.card_le_card hsub).trans ?_
  rw [card_region, card_region, ← mul_assoc]
  refine Nat.mul_le_mul_right _ ?_
  calc (nearCells (nearCells Q)).card ≤ (b + 1) * (nearCells Q).card := card_nearCells_le _
    _ ≤ (b + 1) * ((b + 1) * Q.card) := Nat.mul_le_mul_left _ (card_nearCells_le Q)
    _ = (b + 1) * (b + 1) * Q.card := by ring

end Neighbourhoods

section Conflicts

variable {m b : ℕ}

theorem mem_filter_inst {α : Type*} {s : Finset α} {p : α → Prop} (ip : DecidablePred p)
    {a : α} : a ∈ @Finset.filter α p ip s ↔ a ∈ s ∧ p a :=
  Finset.mem_filter

theorem sum_ite_const_le {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] (c : ℝ)
    (hc : 0 ≤ c) (N : ℕ) (hN : (univ.filter P).card ≤ N) :
    ∑ a, (if P a then c else 0) ≤ N * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hc

theorem card_le_add_two {α : Type*} [DecidableEq α] (S A₁ A₂ : Finset α) (h : S ⊆ A₁ ∪ A₂)
    (c₁ c₂ : ℝ) (h1 : (A₁.card : ℝ) ≤ c₁) (h2 : (A₂.card : ℝ) ≤ c₂) :
    (S.card : ℝ) ≤ c₁ + c₂ := by
  have h4 := Finset.card_le_card h
  have h5 := Finset.card_union_le A₁ A₂
  have h7 : (S.card : ℝ) ≤ (A₁.card : ℝ) + A₂.card := by
    exact_mod_cast h4.trans h5
  linarith

/-- **Conflicts between the events of two places.** The labellings `σ` in the event `B` of the
place `w'` whose labels on the closed neighbourhood of `w'` conflict with the labels of `σ₀` on
the closed neighbourhood of `w`: either the neighbourhoods meet, or `σ` gives a label of `σ₀` to
a place of the neighbourhood of `w'`. -/
theorem card_conflict_place_place_le (L : Finset ((Fin m → Bool) ≃ Fin (2 ^ m)))
    (B : ((Fin m → Bool) ≃ Fin (2 ^ m)) → Prop) [DecidablePred B] (p : ℝ)
    (w w' : Fin m → Bool) (σ₀ : (Fin m → Bool) ≃ Fin (2 ^ m))
    (hPa : ((L.filter B).card : ℝ) ≤ p * L.card)
    (hPb : ∀ j' x, ((L.filter (fun σ => σ (nbhdTuple w' j') = x ∧ B σ)).card : ℝ) ≤
      p * (L.filter (fun σ => σ (nbhdTuple w' j') = x)).card)
    (inst : DecidablePred (fun σ : (Fin m → Bool) ≃ Fin (2 ^ m) =>
      B σ ∧ ∃ u ∈ nbhd w, ∃ u' ∈ nbhd w', ¬(u' = u ↔ σ u' = σ₀ u))) :
    ((@Finset.filter _ (fun σ => B σ ∧ ∃ u ∈ nbhd w, ∃ u' ∈ nbhd w',
        ¬(u' = u ↔ σ u' = σ₀ u)) inst L).card : ℝ) ≤
      (if (nbhd w ∩ nbhd w').Nonempty then p * L.card else 0) +
        ∑ j : Fin (m + 1), ∑ j' : Fin (m + 1),
          p * ((L.filter (fun σ => σ (nbhdTuple w' j') = σ₀ (nbhdTuple w j))).card : ℝ) := by
  have hsub : @Finset.filter _ (fun σ => B σ ∧ ∃ u ∈ nbhd w, ∃ u' ∈ nbhd w',
      ¬(u' = u ↔ σ u' = σ₀ u)) inst L ⊆
      (if (nbhd w ∩ nbhd w').Nonempty then L.filter B else ∅) ∪
        univ.biUnion (fun j : Fin (m + 1) => univ.biUnion (fun j' : Fin (m + 1) =>
          L.filter (fun σ => σ (nbhdTuple w' j') = σ₀ (nbhdTuple w j) ∧ B σ))) := by
    intro σ hσ
    obtain ⟨hσL, hBσ, u, hu, u', hu', hconf⟩ := (mem_filter_inst inst).1 hσ
    by_cases huu : u' = u
    · refine Finset.mem_union_left _ ?_
      have hne : (nbhd w ∩ nbhd w').Nonempty := ⟨u, Finset.mem_inter.2 ⟨hu, huu ▸ hu'⟩⟩
      rw [if_pos hne]
      exact Finset.mem_filter.2 ⟨hσL, hBσ⟩
    · refine Finset.mem_union_right _ ?_
      have h1 : σ u' = σ₀ u := by
        by_contra hne
        exact hconf ⟨fun h' => absurd h' huu, fun h' => absurd h' hne⟩
      obtain ⟨j, rfl⟩ := mem_nbhd.1 hu
      obtain ⟨j', rfl⟩ := mem_nbhd.1 hu'
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_biUnion.2
        ⟨j', Finset.mem_univ _, Finset.mem_filter.2 ⟨hσL, h1, hBσ⟩⟩⟩
  have h1 : (((if (nbhd w ∩ nbhd w').Nonempty then L.filter B else ∅).card : ℕ) : ℝ) ≤
      if (nbhd w ∩ nbhd w').Nonempty then p * L.card else 0 := by
    split_ifs
    · exact hPa
    · simp
  have h2 : (((univ.biUnion (fun j : Fin (m + 1) => univ.biUnion (fun j' : Fin (m + 1) =>
      L.filter (fun σ => σ (nbhdTuple w' j') = σ₀ (nbhdTuple w j) ∧ B σ)))).card : ℕ) : ℝ) ≤
      ∑ j : Fin (m + 1), ∑ j' : Fin (m + 1),
        p * ((L.filter (fun σ => σ (nbhdTuple w' j') = σ₀ (nbhdTuple w j))).card : ℝ) := by
    calc (((univ.biUnion (fun j : Fin (m + 1) => univ.biUnion (fun j' : Fin (m + 1) =>
          L.filter (fun σ => σ (nbhdTuple w' j') = σ₀ (nbhdTuple w j) ∧ B σ)))).card : ℕ) : ℝ)
        ≤ ∑ j : Fin (m + 1), ((univ.biUnion (fun j' : Fin (m + 1) =>
          L.filter (fun σ => σ (nbhdTuple w' j') = σ₀ (nbhdTuple w j) ∧ B σ))).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ j : Fin (m + 1), ∑ j' : Fin (m + 1),
          ((L.filter (fun σ => σ (nbhdTuple w' j') = σ₀ (nbhdTuple w j) ∧ B σ)).card : ℝ) :=
          Finset.sum_le_sum fun j _ => by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ j : Fin (m + 1), ∑ j' : Fin (m + 1),
          p * ((L.filter (fun σ => σ (nbhdTuple w' j') = σ₀ (nbhdTuple w j))).card : ℝ) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ =>
            hPb j' (σ₀ (nbhdTuple w j))
  exact card_le_add_two _ _ _ hsub _ _ h1 h2

/-- **Conflicts with an event, in general.** If the labels of `σ` on `D'` conflict with the
labels of `σ₀` on `D`, then a place of `D'` and a place of `D` lie in the same cell. So the
labellings in the event `B` with such a conflict are at most the labellings in `B`, and there
are none unless the condition `cond` holds. -/
theorem mul_card_conflict_le (hb : b ≤ m) (F : (Fin m → Bool) ≃ Fin (2 ^ m))
    (L : Finset ((Fin m → Bool) ≃ Fin (2 ^ m)))
    (hL : ∀ σ ∈ L, ∀ u, poolOf hb F (σ u) = cellOf hb u)
    (B : ((Fin m → Bool) ≃ Fin (2 ^ m)) → Prop) [DecidablePred B]
    (D D' : Finset (Fin m → Bool)) (σ₀ : (Fin m → Bool) ≃ Fin (2 ^ m))
    (hσ₀ : ∀ u, poolOf hb F (σ₀ u) = cellOf hb u) (lam c : ℝ) (hlam : 0 ≤ lam)
    (hB : lam * ((L.filter B).card : ℝ) ≤ c) (cond : Prop) [Decidable cond]
    (hcond : ∀ u ∈ D, ∀ u' ∈ D', cellOf hb u' = cellOf hb u → cond)
    (inst : DecidablePred (fun σ : (Fin m → Bool) ≃ Fin (2 ^ m) =>
      B σ ∧ ∃ u ∈ D, ∃ u' ∈ D', ¬(u' = u ↔ σ u' = σ₀ u))) :
    lam * ((@Finset.filter _ (fun σ => B σ ∧ ∃ u ∈ D, ∃ u' ∈ D',
        ¬(u' = u ↔ σ u' = σ₀ u)) inst L).card : ℝ) ≤ if cond then c else 0 := by
  by_cases hcd : cond
  · rw [if_pos hcd]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hlam) hB
    exact_mod_cast Finset.card_le_card
      (filter_subset_filter_of_imp _ _ _ _ _
        (fun σ _ (h : B σ ∧ ∃ u ∈ D, ∃ u' ∈ D', ¬(u' = u ↔ σ u' = σ₀ u)) => h.1))
  · rw [if_neg hcd]
    have hempty : @Finset.filter _ (fun σ => B σ ∧ ∃ u ∈ D, ∃ u' ∈ D',
        ¬(u' = u ↔ σ u' = σ₀ u)) inst L = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun σ hσ => ?_
      obtain ⟨hσL, -, u, hu, u', hu', hconf⟩ := (mem_filter_inst inst).1 hσ
      refine hcd (hcond u hu u' hu' ?_)
      by_cases huu : u' = u
      · rw [huu]
      · have h1 : σ u' = σ₀ u := by
          by_contra hne
          exact hconf ⟨fun h' => absurd h' huu, fun h' => absurd h' hne⟩
        rw [← hL σ hσL u', ← hσ₀ u, h1]
    rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]

/-- The sum over all places `w'` of the bounds of `card_conflict_place_place_le`. -/
theorem sum_place_place_le (L : Finset ((Fin m → Bool) ≃ Fin (2 ^ m))) (p : ℝ) (hp : 0 ≤ p)
    (w : Fin m → Bool) (x : Fin (m + 1) → Fin (2 ^ m)) :
    ∑ w' : Fin m → Bool, (2 : ℝ) * ((if (nbhd w ∩ nbhd w').Nonempty then p * L.card else 0) +
      ∑ j : Fin (m + 1), ∑ j' : Fin (m + 1),
        p * ((L.filter (fun σ => σ (nbhdTuple w' j') = x j)).card : ℝ)) ≤
      4 * ((m : ℝ) + 1) ^ 2 * p * L.card := by
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have h1 : ∑ w' : Fin m → Bool, (if (nbhd w ∩ nbhd w').Nonempty then p * (L.card : ℝ) else 0) ≤
      (((m + 1) * (m + 1) : ℕ) : ℝ) * (p * L.card) :=
    sum_ite_const_le _ _ (by positivity) _ (card_filter_nbhd_inter_le w)
  have h2 : ∑ w' : Fin m → Bool, ∑ j : Fin (m + 1), ∑ j' : Fin (m + 1),
      p * ((L.filter (fun σ => σ (nbhdTuple w' j') = x j)).card : ℝ) ≤
      ((m : ℝ) + 1) * (((m : ℝ) + 1) * (p * L.card)) := by
    rw [Finset.sum_comm]
    calc ∑ j : Fin (m + 1), ∑ w' : Fin m → Bool, ∑ j' : Fin (m + 1),
          p * ((L.filter (fun σ => σ (nbhdTuple w' j') = x j)).card : ℝ)
        ≤ ∑ _j : Fin (m + 1), ((m : ℝ) + 1) * (p * L.card) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Finset.sum_comm]
          calc ∑ j' : Fin (m + 1), ∑ w' : Fin m → Bool,
                p * ((L.filter (fun σ => σ (nbhdTuple w' j') = x j)).card : ℝ)
              ≤ ∑ _j' : Fin (m + 1), p * L.card := by
                refine Finset.sum_le_sum fun j' _ => ?_
                rw [← Finset.mul_sum]
                refine mul_le_mul_of_nonneg_left ?_ hp
                exact_mod_cast sum_card_filter_apply_eq_le L (fun w' => nbhdTuple w' j')
                  (nbhdTuple_left_injective j') (x j)
            _ = ((m : ℝ) + 1) * (p * L.card) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                push_cast
                ring
      _ = ((m : ℝ) + 1) * (((m : ℝ) + 1) * (p * L.card)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  push_cast at h1
  nlinarith [h1, h2]

end Conflicts

section LocalLemma

variable {m b : ℕ}

theorem cast_card_filter_le_of_imp {α : Type*} (s : Finset α) (p q : α → Prop)
    (ip : DecidablePred p) [iq : DecidablePred q] (h : ∀ a ∈ s, p a → q a) :
    ((@Finset.filter α p ip s).card : ℝ) ≤ ((s.filter q).card : ℝ) := by
  exact_mod_cast Finset.card_le_card (filter_subset_filter_of_imp s p q ip iq h)

open scoped Classical in
/-- **Step 6: a labelling that avoids all bad events.** There is an event `BP w` for every place
`w`, which depends only on the labels of the closed neighbourhood of `w`, and an event `BG k` for
every set `Qk k` of a disjoint family of sets of cells, which depends only on the labels of the
places in the cells near `Qk k`. Assume:

* `hPa`, `hPb`: the event of a place has probability at most `p`, also among the labellings that
  give a fixed label to a fixed place of the closed neighbourhood;
* `hG`: the event of the set `Qk k`, with the factor `exp (4 p (b + 1) ^ 2 N' + 1 / 2)`, where
  `N'` is the number of the places of the region of `Qk k`, has probability at most `xmax`;
* `hN2`, `hN3`: `4 (m + 1) ^ 2 p + (b + 1) ^ 2 xmax ≤ 1 / 2`, and `xmax` times the number of
  the sets is at most `1 / 4`.

Then some labelling avoids all events. -/
theorem exists_labelling_avoiding {κ : Type*} [Fintype κ] (hb : b ≤ m)
    (F : (Fin m → Bool) ≃ Fin (2 ^ m)) (Qk : κ → Finset (Fin b → Bool))
    (hQdisj : ∀ k k', k ≠ k' → Disjoint (Qk k) (Qk k'))
    (BP : (Fin m → Bool) → ((Fin m → Bool) ≃ Fin (2 ^ m)) → Prop)
    (BG : κ → ((Fin m → Bool) ≃ Fin (2 ^ m)) → Prop)
    (hBP : ∀ w σ σ', (∀ u ∈ nbhd w, σ u = σ' u) → (BP w σ ↔ BP w σ'))
    (hBG : ∀ k σ σ', (∀ u ∈ region hb (nearCells (Qk k)), σ u = σ' u) → (BG k σ ↔ BG k σ'))
    (p xmax : ℝ) (hp : 0 ≤ p) (hx : 0 ≤ xmax)
    (hPa : ∀ w, (((labellings hb F).filter (fun σ => BP w σ)).card : ℝ) ≤
      p * (labellings hb F).card)
    (hPb : ∀ w j x, (((labellings hb F).filter
      (fun σ => σ (nbhdTuple w j) = x ∧ BP w σ)).card : ℝ) ≤
      p * ((labellings hb F).filter (fun σ => σ (nbhdTuple w j) = x)).card)
    (hG : ∀ k, Real.exp (4 * p * ((b : ℝ) + 1) ^ 2 * (region hb (Qk k)).card + 1 / 2) *
      (((labellings hb F).filter (fun σ => BG k σ)).card : ℝ) ≤ xmax * (labellings hb F).card)
    (hN2 : 4 * ((m : ℝ) + 1) ^ 2 * p + ((b : ℝ) + 1) ^ 2 * xmax ≤ 1 / 2)
    (hN3 : (Fintype.card κ : ℝ) * xmax ≤ 1 / 4) :
    ∃ σ ∈ labellings hb F, (∀ w, ¬ BP w σ) ∧ ∀ k, ¬ BG k σ := by
  unfold labellings at hPa hPb hG ⊢
  have hLpos : (0 : ℝ) ≤ (coloredBij (cellOf hb) (poolOf hb F)).card := by positivity
  have hcol : ∀ σ ∈ coloredBij (cellOf hb) (poolOf hb F), ∀ u,
      poolOf hb F (σ u) = cellOf hb u := fun σ hσ => mem_coloredBij.1 hσ
  have hm1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
    have h : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have hb1 : (1 : ℝ) ≤ ((b : ℝ) + 1) ^ 2 := by
    have h : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    nlinarith
  have hp8 : p ≤ 1 / 8 := by
    have h1 : p ≤ ((m : ℝ) + 1) ^ 2 * p := le_mul_of_one_le_left hp hm1
    have h2 : 0 ≤ ((b : ℝ) + 1) ^ 2 * xmax := by positivity
    linarith
  have hx2 : xmax ≤ 1 / 2 := by
    have h1 : xmax ≤ ((b : ℝ) + 1) ^ 2 * xmax := le_mul_of_one_le_left hx hb1
    have h2 : 0 ≤ 4 * ((m : ℝ) + 1) ^ 2 * p := by positivity
    linarith
  suffices h : ∃ σ ∈ coloredBij (cellOf hb) (poolOf hb F),
      ∀ i : (Fin m → Bool) ⊕ κ, ¬ Sum.elim BP BG i σ by
    obtain ⟨σ, hσ, hav⟩ := h
    exact ⟨σ, hσ, fun w => hav (Sum.inl w), fun k => hav (Sum.inr k)⟩
  refine exists_coloredBij_avoiding_events (cellOf hb) (poolOf hb F)
    ⟨F, self_mem_labellings hb F⟩
    (Sum.elim nbhd (fun k => region hb (nearCells (Qk k)))) (Sum.elim BP BG) ?_
    (Sum.elim (fun _ => 2) (fun k => Real.exp
      (4 * p * ((b : ℝ) + 1) ^ 2 * (region hb (Qk k)).card + 1 / 2)))
    (Sum.elim (fun _ => 4 * ((m : ℝ) + 1) ^ 2 * p + ((b : ℝ) + 1) ^ 2 * xmax)
      (fun k => (4 * p * ((b : ℝ) + 1) ^ 2 * (region hb (Qk k)).card + 1 / 2) / 2))
    ?_ ?_ ?_ ?_
  · -- the events depend only on the labels of their places
    rintro (w | k) σ σ' h
    · exact hBP w σ σ' h
    · exact hBG k σ σ' h
  · -- the factors are not negative
    rintro (w | k)
    · exact (show (0 : ℝ) ≤ 2 by norm_num)
    · exact (Real.exp_pos _).le
  · -- a canonical event in a bad event has small weight
    rintro (w | k) σ₀ hσ₀ hbad
    · refine le_trans (mul_le_mul_of_nonneg_left
        (cast_card_filter_le_of_imp _ _ (fun σ => BP w σ) _
          (fun σ _ h => (hBP w σ σ₀ h).2 hbad)) (show (0 : ℝ) ≤ 2 by norm_num)) ?_
      have h1 := hPa w
      have h3 : p * ((coloredBij (cellOf hb) (poolOf hb F)).card : ℝ) ≤
          1 / 8 * (coloredBij (cellOf hb) (poolOf hb F)).card :=
        mul_le_mul_of_nonneg_right hp8 hLpos
      show (2 : ℝ) * _ ≤ _
      linarith
    · refine le_trans (mul_le_mul_of_nonneg_left
        (cast_card_filter_le_of_imp _ _ (fun σ => BG k σ) _
          (fun σ _ h => (hBG k σ σ₀ h).2 hbad)) (Real.exp_pos _).le) ?_
      have h1 := hG k
      have h3 : xmax * ((coloredBij (cellOf hb) (poolOf hb F)).card : ℝ) ≤
          1 / 2 * (coloredBij (cellOf hb) (poolOf hb F)).card :=
        mul_le_mul_of_nonneg_right hx2 hLpos
      show Real.exp (4 * p * ((b : ℝ) + 1) ^ 2 * (region hb (Qk k)).card + 1 / 2) * _ ≤ _
      linarith
  · -- the weights of the conflicting events
    rintro (w | k) σ₀ hσ₀ hbad
    · rw [Fintype.sum_sum_type]
      refine le_trans (add_le_add
        (Finset.sum_le_sum (g := fun w' : Fin m → Bool => (2 : ℝ) *
          ((if (nbhd w ∩ nbhd w').Nonempty then
              p * ((coloredBij (cellOf hb) (poolOf hb F)).card : ℝ) else 0) +
            ∑ j : Fin (m + 1), ∑ j' : Fin (m + 1),
              p * (((coloredBij (cellOf hb) (poolOf hb F)).filter
                (fun σ => σ (nbhdTuple w' j') = σ₀ (nbhdTuple w j))).card : ℝ)))
          fun w' _ => ?_)
        (Finset.sum_le_sum (g := fun k' : κ =>
          if ∃ j, cellOf hb (nbhdTuple w j) ∈ nearCells (Qk k') then
            xmax * ((coloredBij (cellOf hb) (poolOf hb F)).card : ℝ) else 0)
          fun k' _ => ?_)) ?_
      · exact mul_le_mul_of_nonneg_left
          (card_conflict_place_place_le _ (BP w') p w w' σ₀ (hPa w') (hPb w') _)
          (show (0 : ℝ) ≤ 2 by norm_num)
      · exact mul_card_conflict_le hb F _ hcol (BG k') (nbhd w)
          (region hb (nearCells (Qk k'))) σ₀ (hcol σ₀ hσ₀)
          (Real.exp (4 * p * ((b : ℝ) + 1) ^ 2 * (region hb (Qk k')).card + 1 / 2)) _
          (Real.exp_pos _).le (hG k') _
          (fun u hu u' hu' hcell => by
            obtain ⟨j, rfl⟩ := mem_nbhd.1 hu
            exact ⟨j, by rw [← hcell]; exact mem_region.1 hu'⟩) _
      · have hS1 := sum_place_place_le (coloredBij (cellOf hb) (poolOf hb F)) p hp w
          (fun j => σ₀ (nbhdTuple w j))
        have hS2 : ∑ k' : κ, (if ∃ j, cellOf hb (nbhdTuple w j) ∈ nearCells (Qk k') then
            xmax * ((coloredBij (cellOf hb) (poolOf hb F)).card : ℝ) else 0) ≤
            (((b + 1) * (b + 1) : ℕ) : ℝ) *
              (xmax * (coloredBij (cellOf hb) (poolOf hb F)).card) :=
          sum_ite_const_le _ _ (by positivity) _
            (le_trans (Finset.card_le_card
              (filter_subset_filter_of_imp _ _ _ _ _ (fun _ _ h => h)))
              (card_filter_exists_nbhd_near_le hb Qk hQdisj w))
        push_cast at hS2
        show _ ≤ (4 * ((m : ℝ) + 1) ^ 2 * p + ((b : ℝ) + 1) ^ 2 * xmax) *
          ((coloredBij (cellOf hb) (poolOf hb F)).card : ℝ)
        linarith
    · rw [Fintype.sum_sum_type]
      refine le_trans (add_le_add
        (Finset.sum_le_sum (g := fun w' : Fin m → Bool =>
          if ∃ j, cellOf hb (nbhdTuple w' j) ∈ nearCells (Qk k) then
            2 * p * ((coloredBij (cellOf hb) (poolOf hb F)).card : ℝ) else 0)
          fun w' _ => ?_)
        (Finset.sum_le_sum (g := fun _k' : κ =>
          xmax * ((coloredBij (cellOf hb) (poolOf hb F)).card : ℝ)) fun k' _ => ?_)) ?_
      · exact mul_card_conflict_le hb F _ hcol (BP w') (region hb (nearCells (Qk k)))
          (nbhd w') σ₀ (hcol σ₀ hσ₀) 2 _ (by norm_num)
          (by have := hPa w'; linarith) _
          (fun u hu u' hu' hcell => by
            obtain ⟨j, rfl⟩ := mem_nbhd.1 hu'
            exact ⟨j, by rw [hcell]; exact mem_region.1 hu⟩) _
      · exact le_trans (mul_card_conflict_le hb F _ hcol (BG k')
          (region hb (nearCells (Qk k))) (region hb (nearCells (Qk k'))) σ₀ (hcol σ₀ hσ₀)
          (Real.exp (4 * p * ((b : ℝ) + 1) ^ 2 * (region hb (Qk k')).card + 1 / 2)) _
          (Real.exp_pos _).le (hG k') True (fun _ _ _ _ _ => trivial) _)
          (le_of_eq (if_pos trivial))
      · have hS3 : ∑ w' : Fin m → Bool,
            (if ∃ j, cellOf hb (nbhdTuple w' j) ∈ nearCells (Qk k) then
              2 * p * ((coloredBij (cellOf hb) (poolOf hb F)).card : ℝ) else 0) ≤
            (((b + 1) * (b + 1) * (region hb (Qk k)).card : ℕ) : ℝ) *
              (2 * p * (coloredBij (cellOf hb) (poolOf hb F)).card) :=
          sum_ite_const_le _ _ (by positivity) _
            (le_trans (Finset.card_le_card
              (filter_subset_filter_of_imp _ _ _ _ _ (fun _ _ h => h)))
              (card_filter_exists_cell_near_le hb (Qk k)))
        have hS4 : ∑ _k' : κ, xmax * ((coloredBij (cellOf hb) (poolOf hb F)).card : ℝ) =
            (Fintype.card κ : ℝ) * (xmax * (coloredBij (cellOf hb) (poolOf hb F)).card) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have h5 : (Fintype.card κ : ℝ) * xmax *
            (coloredBij (cellOf hb) (poolOf hb F)).card ≤
            1 / 4 * (coloredBij (cellOf hb) (poolOf hb F)).card :=
          mul_le_mul_of_nonneg_right hN3 hLpos
        push_cast at hS3
        show _ ≤ (4 * p * ((b : ℝ) + 1) ^ 2 * (region hb (Qk k)).card + 1 / 2) / 2 *
          ((coloredBij (cellOf hb) (poolOf hb F)).card : ℝ)
        rw [hS4]
        linarith
  · -- the weights are large enough
    rintro (w | k)
    · left
      show (1 : ℝ) ≤ 2 * (1 - (4 * ((m : ℝ) + 1) ^ 2 * p + ((b : ℝ) + 1) ^ 2 * xmax))
      linarith
    · right
      show (1 : ℝ) ≤ Real.exp (4 * p * ((b : ℝ) + 1) ^ 2 * (region hb (Qk k)).card + 1 / 2) *
        Real.exp (-2 * ((4 * p * ((b : ℝ) + 1) ^ 2 * (region hb (Qk k)).card + 1 / 2) / 2))
      rw [← Real.exp_add]
      have h0 : 4 * p * ((b : ℝ) + 1) ^ 2 * (region hb (Qk k)).card + 1 / 2 +
          -2 * ((4 * p * ((b : ℝ) + 1) ^ 2 * (region hb (Qk k)).card + 1 / 2) / 2) = 0 := by
        ring
      rw [h0, Real.exp_zero]

end LocalLemma

end Erdos1035Attempt

#print axioms Erdos1035Attempt.card_conflict_place_place_le
#print axioms Erdos1035Attempt.mul_card_conflict_le
#print axioms Erdos1035Attempt.sum_place_place_le
#print axioms Erdos1035Attempt.exists_labelling_avoiding
