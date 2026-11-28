import FormalConjectures.ErdosProblems.«1035»

/-!
# Erdős Problem 1035 — a Sauer–Spencer packing theorem that respects a colouring

**This file does not prove `Erdos1035.erdos_1035`, nor its negation: the problem stays open.**

`Erdos1035Attempt.exists_packing_colored` is the swap argument of Sauer and Spencer, restricted to
bijections that respect given colourings of the two vertex sets.  Only the degrees towards the colour
class of the vertex that is moved enter the hypothesis.
-/

open SimpleGraph

namespace Erdos1035Attempt

/-- **Sauer–Spencer with colours.** Let `κ` and `τ` colour the vertex sets of `G₁` and `G₂`, and let
`e` be a bijection that respects the colours.  Assume that for every colour-respecting bijection `σ`
and every vertex `u`, at most `B` vertices of `G₂` in the colour class of `u` are adjacent to the
image of a neighbour of `u`, and at most `B` vertices of `G₁` in the colour class of `u` are adjacent
to the preimage of a neighbour of `σ u`.  If every colour class has more than `2 * B` vertices, then
some colour-respecting bijection maps no edge of `G₁` onto an edge of `G₂`. -/
theorem exists_packing_colored {V W ι : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] [DecidableEq ι]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (κ : V → ι) (τ : W → ι) (e : V ≃ W) (he : ∀ v, τ (e v) = κ v) (B : ℕ)
    (h1 : ∀ σ : V ≃ W, (∀ v, τ (σ v) = κ v) → ∀ u,
      ((G₁.neighborFinset u).biUnion
        (fun x => (G₂.neighborFinset (σ x)).filter (fun z => τ z = κ u))).card ≤ B)
    (h2 : ∀ σ : V ≃ W, (∀ v, τ (σ v) = κ v) → ∀ u,
      ((G₂.neighborFinset (σ u)).biUnion
        (fun z => (G₁.neighborFinset (σ.symm z)).filter (fun a => κ a = κ u))).card ≤ B)
    (hN : ∀ u, 2 * B < (Finset.univ.filter (fun a => κ a = κ u)).card) :
    ∃ σ : V ≃ W, (∀ v, τ (σ v) = κ v) ∧ ∀ a b, G₁.Adj a b → ¬ G₂.Adj (σ a) (σ b) := by
  classical
  -- the set of (ordered) conflicts of a bijection
  let conf : (V ≃ W) → Finset (V × V) := fun σ =>
    Finset.univ.filter (fun p => G₁.Adj p.1 p.2 ∧ G₂.Adj (σ p.1) (σ p.2))
  let good : Finset (V ≃ W) := Finset.univ.filter (fun σ => ∀ v, τ (σ v) = κ v)
  have hegood : e ∈ good := by simp [good, he]
  obtain ⟨σ, hσgood, hσ⟩ := Finset.exists_min_image good (fun σ => (conf σ).card) ⟨e, hegood⟩
  have hσc : ∀ v, τ (σ v) = κ v := by simpa [good] using hσgood
  refine ⟨σ, hσc, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨u, v, huv, huv'⟩ := hcon
  -- the two sets of vertices in the class of `u` that must not be swapped with `u`
  let T1 : Finset W :=
    (G₁.neighborFinset u).biUnion (fun x => (G₂.neighborFinset (σ x)).filter (fun z => τ z = κ u))
  let S1 : Finset V := T1.image σ.symm
  let S2 : Finset V :=
    (G₂.neighborFinset (σ u)).biUnion
      (fun z => (G₁.neighborFinset (σ.symm z)).filter (fun a => κ a = κ u))
  have hS1 : S1.card ≤ B := Finset.card_image_le.trans (h1 σ hσc u)
  have hS2 : S2.card ≤ B := h2 σ hσc u
  have hu1 : u ∈ S1 := by
    refine Finset.mem_image.mpr ⟨σ u, ?_, σ.symm_apply_apply u⟩
    refine Finset.mem_biUnion.mpr ⟨v, (G₁.mem_neighborFinset u v).mpr huv, ?_⟩
    exact Finset.mem_filter.mpr ⟨(G₂.mem_neighborFinset (σ v) (σ u)).mpr huv'.symm, hσc u⟩
  have hu2 : u ∈ S2 := by
    refine Finset.mem_biUnion.mpr ⟨σ v, (G₂.mem_neighborFinset (σ u) (σ v)).mpr huv', ?_⟩
    rw [σ.symm_apply_apply]
    exact Finset.mem_filter.mpr ⟨(G₁.mem_neighborFinset v u).mpr huv.symm, rfl⟩
  have hcard : (insert v (S1 ∪ S2)).card < (Finset.univ.filter (fun a => κ a = κ u)).card := by
    have h3 : (S1 ∪ S2).card + (S1 ∩ S2).card = S1.card + S2.card :=
      Finset.card_union_add_card_inter S1 S2
    have h4 : 1 ≤ (S1 ∩ S2).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨hu1, hu2⟩⟩
    have h5 : (insert v (S1 ∪ S2)).card ≤ (S1 ∪ S2).card + 1 := Finset.card_insert_le _ _
    have h6 := hN u
    omega
  obtain ⟨w, hwc, hw⟩ : ∃ w, κ w = κ u ∧ w ∉ insert v (S1 ∪ S2) := by
    by_contra hall
    push Not at hall
    have hsub : Finset.univ.filter (fun a => κ a = κ u) ⊆ insert v (S1 ∪ S2) := by
      intro a ha
      exact hall a (Finset.mem_filter.mp ha).2
    exact absurd (Finset.card_le_card hsub) (not_le.mpr hcard)
  rw [Finset.mem_insert, Finset.mem_union, not_or, not_or] at hw
  obtain ⟨hwv, hw1, hw2⟩ := hw
  have key1 : ∀ x, G₁.Adj u x → ¬ G₂.Adj (σ x) (σ w) := by
    intro x hx hadj
    apply hw1
    refine Finset.mem_image.mpr ⟨σ w, ?_, σ.symm_apply_apply w⟩
    refine Finset.mem_biUnion.mpr ⟨x, (G₁.mem_neighborFinset u x).mpr hx, ?_⟩
    exact Finset.mem_filter.mpr
      ⟨(G₂.mem_neighborFinset (σ x) (σ w)).mpr hadj, (hσc w).trans hwc⟩
  have key2 : ∀ y, G₁.Adj w y → ¬ G₂.Adj (σ u) (σ y) := by
    intro y hy hadj
    apply hw2
    refine Finset.mem_biUnion.mpr ⟨σ y, (G₂.mem_neighborFinset (σ u) (σ y)).mpr hadj, ?_⟩
    rw [σ.symm_apply_apply]
    exact Finset.mem_filter.mpr ⟨(G₁.mem_neighborFinset y w).mpr hy.symm, hwc⟩
  -- swap `u` and `w`
  let ρ : V ≃ W := (Equiv.swap u w).trans σ
  have hρu : ρ u = σ w := by simp [ρ]
  have hρw : ρ w = σ u := by simp [ρ]
  have hρo : ∀ a, a ≠ u → a ≠ w → ρ a = σ a := by
    intro a h1 h2
    simp [ρ, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hρgood : ρ ∈ good := by
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
    intro a
    by_cases hau : a = u
    · rw [hau, hρu, hσc w, hwc]
    · by_cases haw : a = w
      · rw [haw, hρw, hσc u, hwc]
      · rw [hρo a hau haw, hσc a]
  have hsub : conf ρ ⊆ conf σ := by
    rintro ⟨a, b⟩ hp
    simp only [conf, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    obtain ⟨hadj, hadj2⟩ := hp
    refine ⟨hadj, ?_⟩
    by_cases hau : a = u
    · by_cases hbw : b = w
      · rw [hau, hbw] at hadj2 ⊢
        rw [hρu, hρw] at hadj2
        exact hadj2.symm
      · have hbu : b ≠ u := fun hbu => G₁.ne_of_adj hadj (hau.trans hbu.symm)
        rw [hau] at hadj hadj2
        rw [hρu, hρo b hbu hbw] at hadj2
        exact absurd hadj2.symm (key1 b hadj)
    · by_cases haw : a = w
      · by_cases hbu : b = u
        · rw [haw, hbu] at hadj2 ⊢
          rw [hρw, hρu] at hadj2
          exact hadj2.symm
        · have hbw : b ≠ w := fun hbw => G₁.ne_of_adj hadj (haw.trans hbw.symm)
          rw [haw] at hadj hadj2
          rw [hρw, hρo b hbu hbw] at hadj2
          exact absurd hadj2 (key2 b hadj)
      · by_cases hbu : b = u
        · rw [hbu] at hadj hadj2
          rw [hρo a hau haw, hρu] at hadj2
          exact absurd hadj2 (key1 a hadj.symm)
        · by_cases hbw : b = w
          · rw [hbw] at hadj hadj2
            rw [hρo a hau haw, hρw] at hadj2
            exact absurd hadj2.symm (key2 a hadj.symm)
          · rw [hρo a hau haw, hρo b hbu hbw] at hadj2
            exact hadj2
  have hmem : (u, v) ∈ conf σ := by
    simp only [conf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨huv, huv'⟩
  have hnmem : (u, v) ∉ conf ρ := by
    simp only [conf, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    intro _
    have hvu : v ≠ u := (G₁.ne_of_adj huv).symm
    rw [hρu, hρo v hvu (Ne.symm hwv)]
    exact fun h => key1 v huv h.symm
  have hlt : (conf ρ).card < (conf σ).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hnmem (h ▸ hmem)⟩)
  exact absurd (hσ ρ hρgood) (not_le.mpr hlt)

/- ### The hypercube with cells given by a prefix of the coordinates -/

/-- Two adjacent vertices of the hypercube differ by flipping one coordinate. -/
lemma adj_exists_flip {n : ℕ} {u v : Fin n → Bool} (h : (hypercube n).Adj u v) :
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

/-- Every vertex of `Qₙ` has degree at most `n`. -/
lemma degree_hypercube_le (n : ℕ) (v : Fin n → Bool) : (hypercube n).degree v ≤ n := by
  have hsub : (hypercube n).neighborFinset v ⊆
      Finset.univ.image (fun i : Fin n => Function.update v i (!v i)) := by
    intro w hw
    rw [mem_neighborFinset] at hw
    obtain ⟨i, rfl⟩ := adj_exists_flip hw
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  calc (hypercube n).degree v
      = ((hypercube n).neighborFinset v).card := rfl
    _ ≤ (Finset.univ.image (fun i : Fin n => Function.update v i (!v i))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    _ = n := by simp

/-- The first `b` coordinates of a vertex of `Q_{b+t}`. -/
def cubePrefix (b t : ℕ) (v : Fin (b + t) → Bool) : Fin b → Bool := fun i => v (Fin.castAdd t i)

/-- Flipping one coordinate changes at most one coordinate of the prefix. -/
lemma cubePrefix_flip_card (b t : ℕ) (v : Fin (b + t) → Bool) (k : Fin (b + t)) :
    (Finset.univ.filter (fun i : Fin b =>
      cubePrefix b t (Function.update v k (!v k)) i ≠ cubePrefix b t v i)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have hi2 := (Finset.mem_filter.mp hi).2
  have hj2 := (Finset.mem_filter.mp hj).2
  have hi' : Fin.castAdd t i = k := by
    by_contra hne
    exact hi2 (Function.update_of_ne hne _ _)
  have hj' : Fin.castAdd t j = k := by
    by_contra hne
    exact hj2 (Function.update_of_ne hne _ _)
  exact Fin.castAdd_injective b t (hi'.trans hj'.symm)

/-- Vertices with the same prefix still have the same prefix after flipping the same coordinate. -/
lemma cubePrefix_flip_congr (b t : ℕ) {a u : Fin (b + t) → Bool}
    (h : cubePrefix b t a = cubePrefix b t u) (k : Fin (b + t)) :
    cubePrefix b t (Function.update a k (!a k)) = cubePrefix b t (Function.update u k (!u k)) := by
  funext i
  have hi : a (Fin.castAdd t i) = u (Fin.castAdd t i) := congrFun h i
  simp only [cubePrefix]
  by_cases hk : Fin.castAdd t i = k
  · subst hk
    rw [Function.update_self, Function.update_self, hi]
  · rw [Function.update_of_ne hk, Function.update_of_ne hk, hi]

/-- Flipping a fixed coordinate is injective. -/
lemma flip_injective {n : ℕ} (k : Fin n) :
    Function.Injective (fun a : Fin n → Bool => Function.update a k (!a k)) := by
  intro a a' h
  funext j
  have hj := congrFun h j
  by_cases hjk : j = k
  · subst hjk
    simp only [Function.update_self] at hj
    cases ha : a j <;> cases ha' : a' j <;> simp_all
  · simpa [Function.update_of_ne hjk] using hj

/-- **Cells.** Let the vertices of `G` be coloured by `τ` with the vertices of `Q_b`, every colour
class having `2 ^ t` vertices.  Suppose every vertex `z` has at most `d` non-neighbours in each
colour class whose colour differs from the colour of `z` in at most one coordinate.  There is no
condition on the other colour classes.  If `2 * (b + t) * d < 2 ^ t`, then `G` contains a spanning
hypercube `Q_{b+t}`. -/
theorem hypercube_isContained_of_cells (b t d : ℕ) (G : SimpleGraph (Fin (2 ^ (b + t))))
    [DecidableRel G.Adj] (τ : Fin (2 ^ (b + t)) → (Fin b → Bool))
    (hτ : ∀ q, (Finset.univ.filter (fun z => τ z = q)).card = 2 ^ t)
    (hd : ∀ z q, (Finset.univ.filter (fun i => τ z i ≠ q i)).card ≤ 1 →
      ((Gᶜ.neighborFinset z).filter (fun z' => τ z' = q)).card ≤ d)
    (h : 2 * ((b + t) * d) < 2 ^ t) :
    (hypercube (b + t)).IsContained G := by
  -- a bijection that respects the colours
  let φ : (Fin (b + t) → Bool) ≃ (Fin b → Bool) × (Fin t → Bool) :=
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool)).symm.trans
      (Equiv.sumArrowEquivProdArrow (Fin b) (Fin t) Bool)
  have hφ : ∀ v, (φ v).1 = cubePrefix b t v := fun v => rfl
  let c : (Fin t → Bool) ≃ Fin (2 ^ t) := Fintype.equivOfCardEq (by simp)
  let cls : ∀ q : Fin b → Bool, Fin (2 ^ t) ≃ {z // τ z = q} := fun q =>
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_subtype, hτ q])
  let e : (Fin (b + t) → Bool) ≃ Fin (2 ^ (b + t)) :=
    φ.trans ((Equiv.prodCongr (Equiv.refl _) c).trans
      ((Equiv.sigmaEquivProd _ _).symm.trans
        ((Equiv.sigmaCongrRight cls).trans (Equiv.sigmaFiberEquiv τ))))
  have he : ∀ v, τ (e v) = cubePrefix b t v := by
    intro v
    rw [← hφ v]
    exact (cls (φ v).1 (c (φ v).2)).2
  have hκcard : ∀ u : Fin (b + t) → Bool,
      (Finset.univ.filter (fun a => cubePrefix b t a = cubePrefix b t u)).card = 2 ^ t := by
    intro u
    rw [← hτ (cubePrefix b t u)]
    apply Finset.card_nbij' e e.symm
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [he a]
      exact ha
    · intro z hz
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rw [← he (e.symm z), e.apply_symm_apply]
      exact hz
    · intro a _
      exact e.symm_apply_apply a
    · intro z _
      exact e.apply_symm_apply z
  have h1 : ∀ σ : (Fin (b + t) → Bool) ≃ Fin (2 ^ (b + t)),
      (∀ v, τ (σ v) = cubePrefix b t v) → ∀ u,
      (((hypercube (b + t)).neighborFinset u).biUnion
        (fun x => (Gᶜ.neighborFinset (σ x)).filter (fun z => τ z = cubePrefix b t u))).card
        ≤ (b + t) * d := by
    intro σ hσc u
    calc _ ≤ ∑ x ∈ (hypercube (b + t)).neighborFinset u,
            ((Gᶜ.neighborFinset (σ x)).filter (fun z => τ z = cubePrefix b t u)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ (hypercube (b + t)).neighborFinset u, d := by
          apply Finset.sum_le_sum
          intro x hx
          apply hd
          rw [mem_neighborFinset] at hx
          obtain ⟨k, rfl⟩ := adj_exists_flip hx
          rw [hσc]
          exact cubePrefix_flip_card b t u k
      _ = ((hypercube (b + t)).neighborFinset u).card * d := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (b + t) * d := Nat.mul_le_mul_right _ (degree_hypercube_le (b + t) u)
  have h2 : ∀ σ : (Fin (b + t) → Bool) ≃ Fin (2 ^ (b + t)),
      (∀ v, τ (σ v) = cubePrefix b t v) → ∀ u,
      ((Gᶜ.neighborFinset (σ u)).biUnion
        (fun z => ((hypercube (b + t)).neighborFinset (σ.symm z)).filter
          (fun a => cubePrefix b t a = cubePrefix b t u))).card ≤ (b + t) * d := by
    intro σ hσc u
    let A : Fin (b + t) → Finset (Fin (b + t) → Bool) := fun k =>
      Finset.univ.filter (fun a => cubePrefix b t a = cubePrefix b t u ∧
        Gᶜ.Adj (σ u) (σ (Function.update a k (!a k))))
    have hA : ∀ k, (A k).card ≤ d := by
      intro k
      have hq : (Finset.univ.filter (fun i =>
          τ (σ u) i ≠ cubePrefix b t (Function.update u k (!u k)) i)).card ≤ 1 := by
        rw [hσc u]
        refine le_trans (Finset.card_le_card ?_) (cubePrefix_flip_card b t u k)
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact fun h' => hi h'.symm
      refine le_trans ?_ (hd (σ u) (cubePrefix b t (Function.update u k (!u k))) hq)
      apply Finset.card_le_card_of_injOn (fun a => σ (Function.update a k (!a k)))
      · intro a ha
        simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        rw [Finset.mem_coe, Finset.mem_filter, mem_neighborFinset]
        exact ⟨ha.2, (hσc _).trans (cubePrefix_flip_congr b t ha.1 k)⟩
      · intro a _ a' _ haa'
        exact flip_injective k (σ.injective haa')
    calc _ ≤ (Finset.univ.biUnion A).card := by
          apply Finset.card_le_card
          intro a ha
          obtain ⟨z, hz, ha'⟩ := Finset.mem_biUnion.mp ha
          obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha'
          rw [mem_neighborFinset] at ha1 hz
          obtain ⟨k, hk⟩ := adj_exists_flip ha1.symm
          refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, ?_⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha2, ?_⟩
          rw [← hk, σ.apply_symm_apply]
          exact hz
      _ ≤ ∑ k : Fin (b + t), (A k).card := Finset.card_biUnion_le
      _ ≤ ∑ _k : Fin (b + t), d := Finset.sum_le_sum (fun k _ => hA k)
      _ = (b + t) * d := by simp
  have hN : ∀ u : Fin (b + t) → Bool, 2 * ((b + t) * d)
      < (Finset.univ.filter (fun a => cubePrefix b t a = cubePrefix b t u)).card := by
    intro u
    rw [hκcard u]
    exact h
  obtain ⟨σ, -, hσ⟩ := exists_packing_colored (hypercube (b + t)) Gᶜ (cubePrefix b t) τ e he
    ((b + t) * d) h1 h2 hN
  refine ⟨⟨⟨σ, ?_⟩, σ.injective⟩⟩
  intro a b' hab
  by_contra hG
  exact hσ a b' hab ((compl_adj _ _ _).mpr
    ⟨fun heq => (hypercube (b + t)).ne_of_adj hab (σ.injective heq), hG⟩)

end Erdos1035Attempt

#print axioms Erdos1035Attempt.exists_packing_colored
#print axioms Erdos1035Attempt.hypercube_isContained_of_cells
