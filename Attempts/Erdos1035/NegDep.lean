import FormalConjectures.ErdosProblems.«1035»

/-!
# Negative dependency survives products (the induction step of Lemma N)

`POLYNOMIAL_BOUND.md` uses the lopsided local lemma in a product of independent uniform spaces
of bijections. Lemma N there says that the negative-dependency inequality of Lu and Székely
for one space extends to the product. This file proves the step from two factors to their
product, in a counting form, for arbitrary finite uniform spaces.

Events are finite sets. In the factor `Ωᵢ` we have an event `Aᵢ` and events `Bᵢ j`. The
hypothesis `hᵢ` is the negative-dependency inequality for `Aᵢ` and every subfamily of the
`Bᵢ j`:

`|Aᵢ ∩ ⋂_{j ∈ J} (Bᵢ j)ᶜ| * |Ωᵢ| ≤ |Aᵢ| * |⋂_{j ∈ J} (Bᵢ j)ᶜ|`.

The conclusion is the same inequality in `Ω₁ × Ω₂` for the product events `A₁ × A₂` and
`B₁ j × B₂ j`. **This file does not prove Erdős 1035 or Theorem R.**
-/

namespace Erdos1035Attempt

open Finset

section

variable {Ω₁ Ω₂ ι : Type*} [Fintype ι] [DecidableEq Ω₁] [DecidableEq Ω₂] [DecidableEq ι]

/-- Counting the points of `S₁ ×ˢ S₂` that avoid all product events, by the second coordinate. -/
lemma card_filter_avoid_right (B₁ : ι → Finset Ω₁) (B₂ : ι → Finset Ω₂)
    (S₁ : Finset Ω₁) (S₂ : Finset Ω₂) :
    ((S₁ ×ˢ S₂).filter (fun p => ∀ j, ¬ (p.1 ∈ B₁ j ∧ p.2 ∈ B₂ j))).card =
      ∑ ω₂ ∈ S₂, (S₁.filter (fun ω₁ =>
        ∀ j ∈ (univ.filter (fun j => ω₂ ∈ B₂ j) : Finset ι), ω₁ ∉ B₁ j)).card := by
  rw [Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl (fun ω₂ _ => ?_)
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun ω₁ _ => ?_)
  refine if_congr ?_ rfl rfl
  constructor
  · intro h j hj hj'
    exact h j ⟨hj', (Finset.mem_filter.mp hj).2⟩
  · intro h j hj
    exact h j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩) hj.1

/-- The same count by the first coordinate. -/
lemma card_filter_avoid_left (B₁ : ι → Finset Ω₁) (B₂ : ι → Finset Ω₂)
    (S₁ : Finset Ω₁) (S₂ : Finset Ω₂) :
    ((S₁ ×ˢ S₂).filter (fun p => ∀ j, ¬ (p.1 ∈ B₁ j ∧ p.2 ∈ B₂ j))).card =
      ∑ ω₁ ∈ S₁, (S₂.filter (fun ω₂ =>
        ∀ j ∈ (univ.filter (fun j => ω₁ ∈ B₁ j) : Finset ι), ω₂ ∉ B₂ j)).card := by
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun ω₁ _ => ?_)
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun ω₂ _ => ?_)
  refine if_congr ?_ rfl rfl
  constructor
  · intro h j hj hj'
    exact h j ⟨(Finset.mem_filter.mp hj).2, hj'⟩
  · intro h j hj
    exact h j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1⟩) hj.2

end

/-- **Lemma N, induction step.** If `A₁` is negatively dependent on every subfamily of the
events `B₁ j` in `Ω₁`, and `A₂` on every subfamily of the events `B₂ j` in `Ω₂`, then
`A₁ × A₂` is negatively dependent on the family of the product events `B₁ j × B₂ j` in
`Ω₁ × Ω₂` (all spaces with the uniform measure). -/
theorem negative_dependency_prod {Ω₁ Ω₂ ι : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype ι]
    [DecidableEq Ω₁] [DecidableEq Ω₂] [DecidableEq ι]
    (A₁ : Finset Ω₁) (A₂ : Finset Ω₂) (B₁ : ι → Finset Ω₁) (B₂ : ι → Finset Ω₂)
    (h₁ : ∀ J : Finset ι,
      (A₁.filter (fun ω => ∀ j ∈ J, ω ∉ B₁ j)).card * Fintype.card Ω₁ ≤
        A₁.card * ((univ : Finset Ω₁).filter (fun ω => ∀ j ∈ J, ω ∉ B₁ j)).card)
    (h₂ : ∀ J : Finset ι,
      (A₂.filter (fun ω => ∀ j ∈ J, ω ∉ B₂ j)).card * Fintype.card Ω₂ ≤
        A₂.card * ((univ : Finset Ω₂).filter (fun ω => ∀ j ∈ J, ω ∉ B₂ j)).card) :
    ((A₁ ×ˢ A₂).filter (fun p => ∀ j, ¬ (p.1 ∈ B₁ j ∧ p.2 ∈ B₂ j))).card
        * (Fintype.card Ω₁ * Fintype.card Ω₂) ≤
      (A₁.card * A₂.card) *
        ((univ : Finset (Ω₁ × Ω₂)).filter
          (fun p => ∀ j, ¬ (p.1 ∈ B₁ j ∧ p.2 ∈ B₂ j))).card := by
  -- first factor
  have hA : ((A₁ ×ˢ A₂).filter (fun p => ∀ j, ¬ (p.1 ∈ B₁ j ∧ p.2 ∈ B₂ j))).card
      * Fintype.card Ω₁ ≤
      A₁.card * (((univ : Finset Ω₁) ×ˢ A₂).filter
        (fun p => ∀ j, ¬ (p.1 ∈ B₁ j ∧ p.2 ∈ B₂ j))).card := by
    rw [card_filter_avoid_right B₁ B₂ A₁ A₂, card_filter_avoid_right B₁ B₂ univ A₂,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum (fun ω₂ _ => h₁ _)
  -- second factor
  have hB : (((univ : Finset Ω₁) ×ˢ A₂).filter
        (fun p => ∀ j, ¬ (p.1 ∈ B₁ j ∧ p.2 ∈ B₂ j))).card * Fintype.card Ω₂ ≤
      A₂.card * (((univ : Finset Ω₁) ×ˢ (univ : Finset Ω₂)).filter
        (fun p => ∀ j, ¬ (p.1 ∈ B₁ j ∧ p.2 ∈ B₂ j))).card := by
    rw [card_filter_avoid_left B₁ B₂ univ A₂, card_filter_avoid_left B₁ B₂ univ univ,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum (fun ω₁ _ => h₂ _)
  rw [Finset.univ_product_univ] at hB
  calc ((A₁ ×ˢ A₂).filter (fun p => ∀ j, ¬ (p.1 ∈ B₁ j ∧ p.2 ∈ B₂ j))).card
        * (Fintype.card Ω₁ * Fintype.card Ω₂)
      = (((A₁ ×ˢ A₂).filter (fun p => ∀ j, ¬ (p.1 ∈ B₁ j ∧ p.2 ∈ B₂ j))).card
          * Fintype.card Ω₁) * Fintype.card Ω₂ := by ring
    _ ≤ (A₁.card * (((univ : Finset Ω₁) ×ˢ A₂).filter
          (fun p => ∀ j, ¬ (p.1 ∈ B₁ j ∧ p.2 ∈ B₂ j))).card) * Fintype.card Ω₂ :=
        Nat.mul_le_mul_right _ hA
    _ = A₁.card * ((((univ : Finset Ω₁) ×ˢ A₂).filter
          (fun p => ∀ j, ¬ (p.1 ∈ B₁ j ∧ p.2 ∈ B₂ j))).card * Fintype.card Ω₂) := by ring
    _ ≤ A₁.card * (A₂.card * ((univ : Finset (Ω₁ × Ω₂)).filter
          (fun p => ∀ j, ¬ (p.1 ∈ B₁ j ∧ p.2 ∈ B₂ j))).card) :=
        Nat.mul_le_mul_left _ hB
    _ = (A₁.card * A₂.card) * ((univ : Finset (Ω₁ × Ω₂)).filter
          (fun p => ∀ j, ¬ (p.1 ∈ B₁ j ∧ p.2 ∈ B₂ j))).card := by ring

end Erdos1035Attempt

#print axioms Erdos1035Attempt.negative_dependency_prod
