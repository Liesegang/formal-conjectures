import FormalConjectures.ErdosProblems.«1035»

/-!
# A counting lemma for candidate sets (Lemma K and Lemma K′ of `KILL_COUNTING.md`)

**This file does not prove Erdős 1035.** It proves one ingredient of the human-style proof of
Theorem R (`POLYNOMIAL_BOUND.md`). Theorem R as a whole is not formalized.

## Setting

A tuple `w : Fin n → Ω` chooses the sets `P i (w i) : Finset Y`. The tuple is uniform on a finite
set `S` of tuples. The set `fiber S i w` holds the values of coordinate `i` for which `w`, changed
at `i`, stays in `S`. A statement "conditionally on the other coordinates" is a statement about
the uniform distribution on a fibre.

`KILL_COUNTING.md` states Lemma K′ for an arbitrary joint distribution with finitely many values.
This file proves it for the uniform distribution on a set of tuples. `POLYNOMIAL_BOUND.md` applies
the lemma to the values of random bijections at `n` places, which have such a distribution; that
application is not formalized.

## Main results

* `card_few_survivors_le`: Lemma K′. If every element of `T` is covered with conditional
  probability at most `μ`, the chosen sets are small, and a chosen set covers more than the
  proportion `η₂` of a fixed large set with conditional probability at most `κ`, then fewer than
  `N / 2 * exp (-1.39 t)` elements of `T` survive with probability at most
  `(n κ) ^ (r + 1) + (r + 1) n ^ r (e μ n / t) ^ t`.
* `card_few_survivors_le_of_param`: the same with the parameters `a` and `η₀` of
  `KILL_COUNTING.md`.
* `card_few_survivors_le_of_independent`: Lemma K, the case of independent choices (`S` is the set
  of all tuples).
* `card_forall_notMem_ge`: an element that is covered with conditional probability at most `μ` in
  every coordinate lies outside all chosen sets with probability at least `(1 - μ) ^ n`
  (estimate (E4) of `POLYNOMIAL_BOUND.md`).

## Steps of the proof

* `sum_mul_le_of_fiber_le`: a bound on the mean in every fibre gives a bound on the mean in `S`.
* `card_tail_le`: the tail event, by an exponential moment and Markov's inequality.
* `exists_heavyC_of_tail` and `exists_heavy_family`: Step 1, which is deterministic.
* `card_forall_heavyAt_le`: Claim Q.
-/

namespace Erdos1035Attempt

open Finset

/- ### Fibres of a set of tuples -/

section Fiber

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω]

/-- The values of coordinate `i` for which the tuple `w`, changed at `i`, lies in `S`. -/
def fiber (S : Finset (ι → Ω)) (i : ι) (w : ι → Ω) : Finset Ω :=
  univ.filter (fun x => Function.update w i x ∈ S)

theorem mem_fiber {S : Finset (ι → Ω)} {i : ι} {w : ι → Ω} {x : Ω} :
    x ∈ fiber S i w ↔ Function.update w i x ∈ S := by
  simp [fiber]

theorem fiber_update (S : Finset (ι → Ω)) (i : ι) (w : ι → Ω) (x : Ω) :
    fiber S i (Function.update w i x) = fiber S i w := by
  ext z
  simp [mem_fiber]

theorem self_mem_fiber {S : Finset (ι → Ω)} {w : ι → Ω} (hw : w ∈ S) (i : ι) :
    w i ∈ fiber S i w := by
  simpa [mem_fiber] using hw

/-- Resampling one coordinate inside its fibre does not change a sum over `S`. -/
theorem sum_fiber_resample (S : Finset (ι → Ω)) (i : ι) (φ G : (ι → Ω) → ℝ)
    (hφ : ∀ w x, φ (Function.update w i x) = φ w) :
    ∑ w ∈ S, φ w * ∑ x ∈ fiber S i w, G (Function.update w i x) =
      ∑ w ∈ S, φ w * ((fiber S i w).card * G w) := by
  have h1 : ∀ F : (ι → Ω) → Ω → ℝ, ∑ w ∈ S, ∑ x ∈ fiber S i w, F w x =
      ∑ p ∈ S.sigma (fun w => fiber S i w), F p.1 p.2 := fun F => by
    rw [Finset.sum_sigma]
  calc ∑ w ∈ S, φ w * ∑ x ∈ fiber S i w, G (Function.update w i x)
      = ∑ w ∈ S, ∑ x ∈ fiber S i w, φ w * G (Function.update w i x) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ p ∈ S.sigma (fun w => fiber S i w), φ p.1 * G (Function.update p.1 i p.2) :=
        h1 (fun w x => φ w * G (Function.update w i x))
    _ = ∑ p ∈ S.sigma (fun w => fiber S i w), φ p.1 * G p.1 := by
        refine Finset.sum_nbij' (fun p => ⟨Function.update p.1 i p.2, p.1 i⟩)
          (fun p => ⟨Function.update p.1 i p.2, p.1 i⟩) ?_ ?_ ?_ ?_ ?_
        · rintro ⟨w, x⟩ hp
          rw [Finset.mem_sigma] at hp ⊢
          refine ⟨mem_fiber.1 hp.2, ?_⟩
          rw [fiber_update]
          exact self_mem_fiber hp.1 i
        · rintro ⟨w, x⟩ hp
          rw [Finset.mem_sigma] at hp ⊢
          refine ⟨mem_fiber.1 hp.2, ?_⟩
          rw [fiber_update]
          exact self_mem_fiber hp.1 i
        · rintro ⟨w, x⟩ -
          simp
        · rintro ⟨w, x⟩ -
          simp
        · rintro ⟨w, x⟩ -
          simp only
          rw [hφ]
    _ = ∑ w ∈ S, ∑ x ∈ fiber S i w, φ w * G w := (h1 (fun w _ => φ w * G w)).symm
    _ = ∑ w ∈ S, φ w * ((fiber S i w).card * G w) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- If the mean of `g` on every fibre of coordinate `i` is at most `c`, and `h ≥ 0` does not
depend on coordinate `i`, then `∑ h * g ≤ c * ∑ h`. -/
theorem sum_mul_le_of_fiber_le (S : Finset (ι → Ω)) (i : ι) (h g : (ι → Ω) → ℝ) (c : ℝ)
    (hh0 : ∀ w, 0 ≤ h w) (hh : ∀ w x, h (Function.update w i x) = h w)
    (hg : ∀ w ∈ S, ∑ x ∈ fiber S i w, g (Function.update w i x) ≤ c * (fiber S i w).card) :
    ∑ w ∈ S, h w * g w ≤ c * ∑ w ∈ S, h w := by
  have hpos : ∀ w ∈ S, (0 : ℝ) < (fiber S i w).card := fun w hw =>
    Nat.cast_pos.2 (Finset.card_pos.2 ⟨w i, self_mem_fiber hw i⟩)
  have key := sum_fiber_resample S i (fun w => h w / (fiber S i w).card) g
    (fun w x => by simp only [fiber_update, hh])
  calc ∑ w ∈ S, h w * g w
      = ∑ w ∈ S, h w / (fiber S i w).card * ((fiber S i w).card * g w) := by
        refine Finset.sum_congr rfl fun w hw => ?_
        have := (hpos w hw).ne'
        field_simp
    _ = ∑ w ∈ S, h w / (fiber S i w).card * ∑ x ∈ fiber S i w, g (Function.update w i x) :=
        key.symm
    _ ≤ ∑ w ∈ S, h w / (fiber S i w).card * (c * (fiber S i w).card) := by
        refine Finset.sum_le_sum fun w hw => ?_
        exact mul_le_mul_of_nonneg_left (hg w hw) (div_nonneg (hh0 w) (Nat.cast_nonneg _))
    _ = c * ∑ w ∈ S, h w := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w hw => ?_
        have := (hpos w hw).ne'
        field_simp

/-- If an event has proportion at most `c` in every fibre of coordinate `i`, then it has
proportion at most `c` in `S`. -/
theorem card_filter_le_of_fiber_le (S : Finset (ι → Ω)) (i : ι) (p : (ι → Ω) → Prop)
    [DecidablePred p] (c : ℝ)
    (hp : ∀ w ∈ S, (((fiber S i w).filter (fun x => p (Function.update w i x))).card : ℝ) ≤
      c * (fiber S i w).card) :
    ((S.filter p).card : ℝ) ≤ c * S.card := by
  have := sum_mul_le_of_fiber_le S i (fun _ => 1) (fun w => if p w then 1 else 0) c
    (fun _ => zero_le_one) (fun _ _ => rfl) (fun w hw => by
      rw [Finset.sum_boole]
      exact hp w hw)
  simpa [Finset.sum_boole] using this

end Fiber

/- ### Several heavy steps at once (Claim Q) -/

section Heavy

variable {ι Ω Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω] [DecidableEq Y]

/-- The set `A h w` minus the sets `P j (w j)` of the other indices `j` of `H`. -/
def dset (P : ι → Ω → Finset Y) (H : Finset ι) (A : ι → (ι → Ω) → Finset Y) (h : ι)
    (w : ι → Ω) : Finset Y :=
  A h w \ (H.erase h).biUnion (fun j => P j (w j))

/-- The set `dset P H A h w` has at least `m` elements, and `P h (w h)` contains more than half
of them. -/
def HeavyAt (P : ι → Ω → Finset Y) (m : ℝ) (H : Finset ι) (A : ι → (ι → Ω) → Finset Y) (h : ι)
    (w : ι → Ω) : Prop :=
  m ≤ ((dset P H A h w).card : ℝ) ∧
    ((dset P H A h w).card : ℝ) / 2 < ((P h (w h) ∩ dset P H A h w).card : ℝ)

/-- Every step of `H` is heavy. -/
def AllHeavyAt (P : ι → Ω → Finset Y) (m : ℝ) (H : Finset ι) (A : ι → (ι → Ω) → Finset Y)
    (w : ι → Ω) : Prop :=
  ∀ h ∈ H, HeavyAt P m H A h w

omit [Fintype ι] [Fintype Ω] [DecidableEq Ω] in
theorem dset_erase (P : ι → Ω → Finset Y) (H : Finset ι) (A : ι → (ι → Ω) → Finset Y)
    {s h : ι} (hs : s ∈ H) (hsh : s ≠ h) (w : ι → Ω) :
    dset P (H.erase s) (fun h w => A h w \ P s (w s)) h w = dset P H A h w := by
  unfold dset
  have : H.erase h = insert s ((H.erase s).erase h) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hjh, hjH⟩
      by_cases hjs : j = s
      · exact Or.inl hjs
      · exact Or.inr ⟨hjh, hjs, hjH⟩
    · rintro (rfl | ⟨hjh, -, hjH⟩)
      · exact ⟨hsh, hs⟩
      · exact ⟨hjh, hjH⟩
  rw [this, Finset.biUnion_insert]
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

omit [Fintype ι] [Fintype Ω] [DecidableEq Ω] in
/-- If step `h₀` is heavy, then `A h₀ w` is large and one of the sets of `H` covers more than
the proportion `η₂` of it. -/
theorem exists_large_inter_of_heavyAt (P : ι → Ω → Finset Y) (m η₂ : ℝ)
    (hη₂' : η₂ ≤ 1 / 4) (H : Finset ι) (hk : 2 * (H.card : ℝ) * η₂ ≤ 1)
    (A : ι → (ι → Ω) → Finset Y) {h₀ : ι} (hh₀ : h₀ ∈ H) (w : ι → Ω)
    (hw : HeavyAt P m H A h₀ w) :
    m ≤ ((A h₀ w).card : ℝ) ∧
      ∃ s ∈ H, η₂ * (A h₀ w).card < ((P s (w s) ∩ A h₀ w).card : ℝ) := by
  obtain ⟨hm, hheavy⟩ := hw
  set D := dset P H A h₀ w with hD
  have hDA : D ⊆ A h₀ w := Finset.sdiff_subset
  have hDA' : (D.card : ℝ) ≤ (A h₀ w).card := by exact_mod_cast Finset.card_le_card hDA
  refine ⟨hm.trans hDA', ?_⟩
  by_contra hcon
  push Not at hcon
  set U := (H.erase h₀).biUnion (fun j => P j (w j)) with hU
  have hsplit : (D.card : ℝ) + ((A h₀ w ∩ U).card : ℝ) = (A h₀ w).card := by
    exact_mod_cast Finset.card_sdiff_add_card_inter (A h₀ w) U
  have hA0 : (0 : ℝ) ≤ (A h₀ w).card := Nat.cast_nonneg _
  have hAU : ((A h₀ w ∩ U).card : ℝ) ≤ (H.card : ℝ) * (η₂ * (A h₀ w).card) := by
    have h1 : A h₀ w ∩ U ⊆ (H.erase h₀).biUnion (fun j => P j (w j) ∩ A h₀ w) := by
      intro y hy
      rw [Finset.mem_inter, hU, Finset.mem_biUnion] at hy
      obtain ⟨hyA, j, hj, hyj⟩ := hy
      exact Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_inter.2 ⟨hyj, hyA⟩⟩
    have h2 : ((H.erase h₀).card : ℝ) ≤ H.card := by
      exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
    have h3 : (0 : ℝ) ≤ η₂ * (A h₀ w).card := by
      have := hcon h₀ hh₀
      exact le_trans (Nat.cast_nonneg _) this
    calc ((A h₀ w ∩ U).card : ℝ)
        ≤ (((H.erase h₀).biUnion (fun j => P j (w j) ∩ A h₀ w)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card h1
      _ ≤ ∑ j ∈ H.erase h₀, ((P j (w j) ∩ A h₀ w).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ j ∈ H.erase h₀, η₂ * (A h₀ w).card :=
          Finset.sum_le_sum fun j hj => hcon j (Finset.mem_of_mem_erase hj)
      _ = ((H.erase h₀).card : ℝ) * (η₂ * (A h₀ w).card) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (H.card : ℝ) * (η₂ * (A h₀ w).card) := mul_le_mul_of_nonneg_right h2 h3
  have h0 := hcon h₀ hh₀
  have hPD : ((P h₀ (w h₀) ∩ D).card : ℝ) ≤ (P h₀ (w h₀) ∩ A h₀ w).card := by
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl _) hDA)
  nlinarith [mul_nonneg (sub_nonneg.2 hη₂') hA0]

open scoped Classical in
/-- **Claim Q.** Let the sets `A h w` not depend on the coordinates in `H`. If in every fibre of
a coordinate of `H` at most the proportion `κ` of the values gives a set that covers more than
the proportion `η₂` of a fixed large set, then all steps of `H` are heavy for at most the
proportion `|H|! κ ^ |H|` of the tuples. -/
theorem card_forall_heavyAt_le (P : ι → Ω → Finset Y) (T : Finset Y) (m η₂ κ : ℝ) (hκ : 0 ≤ κ)
    (hη₂ : 0 ≤ η₂) (hη₂' : η₂ ≤ 1 / 4) (k : ℕ) :
    ∀ H : Finset ι, H.card = k → 2 * (k : ℝ) * η₂ ≤ 1 →
      ∀ (S : Finset (ι → Ω)) (A : ι → (ι → Ω) → Finset Y),
        (∀ h w, A h w ⊆ T) →
        (∀ h ∈ H, ∀ i ∈ H, ∀ w x, A h (Function.update w i x) = A h w) →
        (∀ i ∈ H, ∀ w ∈ S, ∀ C ⊆ T, m ≤ (C.card : ℝ) →
          (((fiber S i w).filter (fun x => η₂ * C.card < ((P i x ∩ C).card : ℝ))).card : ℝ) ≤
            κ * (fiber S i w).card) →
        ((S.filter (fun w => AllHeavyAt P m H A w)).card : ℝ) ≤
          k.factorial * κ ^ k * S.card := by
  induction k with
  | zero =>
    intro H _ _ S A _ _ _
    simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, one_mul]
    exact_mod_cast Finset.card_filter_le _ _
  | succ k ih =>
    intro H hH hk S A hAT hA hS3
    have hk' : 2 * (k : ℝ) * η₂ ≤ 1 := by
      push_cast at hk
      nlinarith
    obtain ⟨h₀, hh₀⟩ : H.Nonempty := Finset.card_pos.1 (by omega)
    have hcover : S.filter (fun w => AllHeavyAt P m H A w) ⊆
        H.biUnion (fun s => (S.filter (fun w => m ≤ ((A h₀ w).card : ℝ) ∧
            η₂ * (A h₀ w).card < ((P s (w s) ∩ A h₀ w).card : ℝ))).filter
          (fun w => AllHeavyAt P m (H.erase s) (fun h w => A h w \ P s (w s)) w)) := by
      intro w hw
      rw [Finset.mem_filter] at hw
      obtain ⟨hmA, s, hs, hsF⟩ := exists_large_inter_of_heavyAt P m η₂ hη₂' H
        (by rw [hH]; exact hk) A hh₀ w (hw.2 h₀ hh₀)
      refine Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_filter.2
        ⟨Finset.mem_filter.2 ⟨hw.1, hmA, hsF⟩, fun h hh => ?_⟩⟩
      have hhs : s ≠ h := (Finset.ne_of_mem_erase hh).symm
      have := hw.2 h (Finset.mem_of_mem_erase hh)
      unfold HeavyAt at this ⊢
      rw [dset_erase P H A hs hhs w]
      exact this
    have hs : ∀ s ∈ H, ((((S.filter (fun w => m ≤ ((A h₀ w).card : ℝ) ∧
            η₂ * (A h₀ w).card < ((P s (w s) ∩ A h₀ w).card : ℝ))).filter
          (fun w => AllHeavyAt P m (H.erase s) (fun h w => A h w \ P s (w s)) w)).card : ℝ)) ≤
        k.factorial * κ ^ k * (κ * S.card) := by
      intro s hs
      set S' := S.filter (fun w => m ≤ ((A h₀ w).card : ℝ) ∧
            η₂ * (A h₀ w).card < ((P s (w s) ∩ A h₀ w).card : ℝ)) with hS'
      have hfib : ∀ i ∈ H.erase s, ∀ w ∈ S', fiber S' i w = fiber S i w := by
        intro i hi w hw
        have his : s ≠ i := (Finset.ne_of_mem_erase hi).symm
        have hiH := Finset.mem_of_mem_erase hi
        rw [hS', Finset.mem_filter] at hw
        ext x
        rw [mem_fiber, mem_fiber, hS', Finset.mem_filter, hA h₀ hh₀ i hiH,
          Function.update_of_ne his]
        exact and_iff_left hw.2
      have h1 := ih (H.erase s) (by rw [Finset.card_erase_of_mem hs, hH]; omega) hk' S'
        (fun h w => A h w \ P s (w s)) (fun h w => Finset.sdiff_subset.trans (hAT h w))
        (fun h hh i hi w x => by
          have his : s ≠ i := (Finset.ne_of_mem_erase hi).symm
          rw [hA h (Finset.mem_of_mem_erase hh) i (Finset.mem_of_mem_erase hi),
            Function.update_of_ne his])
        (fun i hi w hw C hC hmC => by
          rw [hfib i hi w hw]
          exact hS3 i (Finset.mem_of_mem_erase hi) w (Finset.mem_filter.1 hw).1 C hC hmC)
      have h2 : (S'.card : ℝ) ≤ κ * S.card := by
        refine card_filter_le_of_fiber_le S s _ κ fun w hw => ?_
        by_cases hmA : m ≤ ((A h₀ w).card : ℝ)
        · refine le_trans ?_ (hS3 s hs w hw (A h₀ w) (hAT h₀ w) hmA)
          have : (fiber S s w).filter (fun x =>
              m ≤ ((A h₀ (Function.update w s x)).card : ℝ) ∧
              η₂ * (A h₀ (Function.update w s x)).card <
                ((P s (Function.update w s x s) ∩ A h₀ (Function.update w s x)).card : ℝ)) ⊆
              (fiber S s w).filter
                (fun x => η₂ * (A h₀ w).card < ((P s x ∩ A h₀ w).card : ℝ)) := by
            intro x hx
            rw [Finset.mem_filter] at hx ⊢
            refine ⟨hx.1, ?_⟩
            have := hx.2.2
            rwa [hA h₀ hh₀ s hs, Function.update_self] at this
          exact_mod_cast Finset.card_le_card this
        · have : (fiber S s w).filter (fun x =>
              m ≤ ((A h₀ (Function.update w s x)).card : ℝ) ∧
              η₂ * (A h₀ (Function.update w s x)).card <
                ((P s (Function.update w s x s) ∩ A h₀ (Function.update w s x)).card : ℝ)) =
              ∅ := by
            refine Finset.filter_eq_empty_iff.2 fun x _ hx => hmA ?_
            have := hx.1
            rwa [hA h₀ hh₀ s hs] at this
          rw [this]
          simp only [Finset.card_empty, Nat.cast_zero]
          positivity
      calc _ ≤ k.factorial * κ ^ k * (S'.card : ℝ) := h1
        _ ≤ k.factorial * κ ^ k * (κ * S.card) := by gcongr
    have h5 := (Nat.cast_le (α := ℝ)).2 ((Finset.card_le_card hcover).trans Finset.card_biUnion_le)
    push_cast at h5
    refine h5.trans ((Finset.sum_le_sum hs).trans (le_of_eq ?_))
    rw [Finset.sum_const, hH, nsmul_eq_mul, Nat.factorial_succ]
    push_cast
    ring

end Heavy

/- ### Chains of sets: the deterministic part -/

section Chain

variable {Y : Type*} [DecidableEq Y] {n : ℕ}

/-- The part of `T` that is left before step `k`, when the sets with index in `J` are removed
first. -/
def chain (T : Finset Y) (Q : Fin n → Finset Y) (J : Finset (Fin n)) (k : ℕ) : Finset Y :=
  T \ (univ.filter (fun j : Fin n => j ∈ J ∨ (j : ℕ) < k)).biUnion Q

/-- The set `T` minus the sets `Q j` with `j ≠ h` and (`j ∈ H` or `j < h`). -/
def core (T : Finset Y) (Q : Fin n → Finset Y) (H : Finset (Fin n)) (h : Fin n) : Finset Y :=
  T \ (univ.filter (fun j : Fin n => j ≠ h ∧ (j ∈ H ∨ j < h))).biUnion Q

/-- Step `h` is heavy: `core T Q H h` has at least `m` elements, and `Q h` contains more than
half of them. -/
def HeavyC (T : Finset Y) (Q : Fin n → Finset Y) (m : ℝ) (H : Finset (Fin n)) (h : Fin n) :
    Prop :=
  m ≤ ((core T Q H h).card : ℝ) ∧
    ((core T Q H h).card : ℝ) / 2 < ((Q h ∩ core T Q H h).card : ℝ)

/-- The proportion of the chain that step `i` removes. -/
noncomputable def ratio (T : Finset Y) (Q : Fin n → Finset Y) (J : Finset (Fin n))
    (i : Fin n) : ℝ :=
  ((Q i ∩ chain T Q J i).card : ℝ) / (chain T Q J i).card

theorem filter_lt_succ {k : ℕ} (hk : k < n) :
    univ.filter (fun i : Fin n => (i : ℕ) < k + 1) =
      insert ⟨k, hk⟩ (univ.filter (fun i : Fin n => (i : ℕ) < k)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
    Nat.lt_add_one_iff, Nat.le_iff_lt_or_eq]
  tauto

theorem notMem_filter_lt {k : ℕ} (hk : k < n) :
    (⟨k, hk⟩ : Fin n) ∉ univ.filter (fun i : Fin n => (i : ℕ) < k) := by
  simp

theorem chain_zero (T : Finset Y) (Q : Fin n → Finset Y) (J : Finset (Fin n)) :
    chain T Q J 0 = T \ J.biUnion Q := by
  unfold chain
  have : univ.filter (fun j : Fin n => j ∈ J ∨ (j : ℕ) < 0) = J := by
    ext j
    simp
  rw [this]

theorem chain_last (T : Finset Y) (Q : Fin n → Finset Y) (J : Finset (Fin n)) :
    chain T Q J n = T \ univ.biUnion Q := by
  unfold chain
  have : univ.filter (fun j : Fin n => j ∈ J ∨ (j : ℕ) < n) = univ := by
    ext j
    simp
  rw [this]

theorem chain_succ (T : Finset Y) (Q : Fin n → Finset Y) (J : Finset (Fin n)) {k : ℕ}
    (hk : k < n) : chain T Q J (k + 1) = chain T Q J k \ Q ⟨k, hk⟩ := by
  unfold chain
  have : univ.filter (fun j : Fin n => j ∈ J ∨ (j : ℕ) < k + 1) =
      insert ⟨k, hk⟩ (univ.filter (fun j : Fin n => j ∈ J ∨ (j : ℕ) < k)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
      Nat.lt_add_one_iff, Nat.le_iff_lt_or_eq]
    tauto
  rw [this, Finset.biUnion_insert]
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

theorem chain_eq_core (T : Finset Y) (Q : Fin n → Finset Y) {J : Finset (Fin n)} {h : Fin n}
    (hh : h ∉ J) : chain T Q J h = core T Q J h := by
  unfold chain core
  have : univ.filter (fun j : Fin n => j ∈ J ∨ (j : ℕ) < (h : ℕ)) =
      univ.filter (fun j : Fin n => j ≠ h ∧ (j ∈ J ∨ j < h)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_fin_lt]
    constructor
    · rintro (hj | hj)
      · exact ⟨fun e => hh (e ▸ hj), Or.inl hj⟩
      · exact ⟨hj.ne, Or.inr hj⟩
    · exact fun hj => hj.2
  rw [this]

theorem core_insert_of_lt (T : Finset Y) (Q : Fin n → Finset Y) (J : Finset (Fin n))
    {h k : Fin n} (hhk : h < k) : core T Q (insert h J) k = core T Q J k := by
  unfold core
  have : univ.filter (fun j : Fin n => j ≠ k ∧ (j ∈ insert h J ∨ j < k)) =
      univ.filter (fun j : Fin n => j ≠ k ∧ (j ∈ J ∨ j < k)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨hjk, (hj | hj) | hj⟩
      · exact ⟨hjk, Or.inr (hj ▸ hhk)⟩
      · exact ⟨hjk, Or.inl hj⟩
      · exact ⟨hjk, Or.inr hj⟩
    · rintro ⟨hjk, hj | hj⟩
      · exact ⟨hjk, Or.inl (Or.inr hj)⟩
      · exact ⟨hjk, Or.inr hj⟩
  rw [this]

theorem core_insert_self (T : Finset Y) (Q : Fin n → Finset Y) (J : Finset (Fin n))
    (h : Fin n) : core T Q (insert h J) h = core T Q J h := by
  unfold core
  have : univ.filter (fun j : Fin n => j ≠ h ∧ (j ∈ insert h J ∨ j < h)) =
      univ.filter (fun j : Fin n => j ≠ h ∧ (j ∈ J ∨ j < h)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    tauto
  rw [this]

theorem ratio_mk (T : Finset Y) (Q : Fin n → Finset Y) (J : Finset (Fin n)) {k : ℕ}
    (hk : k < n) : ratio T Q J ⟨k, hk⟩ =
      ((Q ⟨k, hk⟩ ∩ chain T Q J k).card : ℝ) / (chain T Q J k).card :=
  rfl

theorem ratio_nonneg (T : Finset Y) (Q : Fin n → Finset Y) (J : Finset (Fin n)) (i : Fin n) :
    0 ≤ ratio T Q J i :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem ratio_le_one (T : Finset Y) (Q : Fin n → Finset Y) (J : Finset (Fin n)) (i : Fin n) :
    ratio T Q J i ≤ 1 := by
  unfold ratio
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card Finset.inter_subset_right

theorem ratio_eq_zero_of_mem (T : Finset Y) (Q : Fin n → Finset Y) {J : Finset (Fin n)}
    {i : Fin n} (hi : i ∈ J) : ratio T Q J i = 0 := by
  unfold ratio
  have : Q i ∩ chain T Q J i = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun y hy => ?_
    unfold chain at hy
    rw [Finset.mem_inter, Finset.mem_sdiff] at hy
    exact hy.2.2 (Finset.mem_biUnion.2 ⟨i, by simp [hi], hy.1⟩)
  rw [this]
  simp

/-- On `[0, 1/2]` the function `1 - x` is at least `exp (-1.39 x)`. -/
theorem exp_neg_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Real.exp (-1.39 * x) ≤ 1 - x := by
  have h2 : Real.exp (-0.695) ≤ 1 / 2 := by
    have h3 : (-0.695 : ℝ) ≤ -Real.log 2 := by
      have := Real.log_two_lt_d9
      linarith
    calc Real.exp (-0.695) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.2 h3
      _ = 1 / 2 := by
          rw [Real.exp_neg, Real.exp_log (by norm_num)]
          norm_num
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-0.695 : ℝ))
    (show (0 : ℝ) ≤ 1 - 2 * x by linarith) (show (0 : ℝ) ≤ 2 * x by linarith) (by ring)
  have harg : (1 - 2 * x) • (0 : ℝ) + (2 * x) • (-0.695 : ℝ) = -1.39 * x := by
    simp only [smul_eq_mul]
    ring
  rw [harg] at hconv
  simp only [smul_eq_mul, Real.exp_zero] at hconv
  nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * x by linarith)]

/-- If the proportions removed along the chain of `J` add up to at most `t`, the chain starts
with at least `N / 2` elements and ends with fewer than `N / 2 * exp (-1.39 t)`, then some step
outside `J` is heavy. -/
theorem exists_heavyC_of_tail (T : Finset Y) (Q : Fin n → Finset Y) (J : Finset (Fin n))
    (N t : ℝ) (hN : 0 < N) (hsize : N / 2 ≤ ((T \ J.biUnion Q).card : ℝ))
    (htail : ∑ i, ratio T Q J i ≤ t)
    (hR : ((T \ univ.biUnion Q).card : ℝ) < N / 2 * Real.exp (-1.39 * t)) :
    ∃ k, k ∉ J ∧ HeavyC T Q (N / 2 * Real.exp (-1.39 * t)) J k := by
  by_contra hcon
  push Not at hcon
  have key : ∀ k, k ≤ n →
      N / 2 * Real.exp (-1.39 * ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < k),
        ratio T Q J i) ≤ ((chain T Q J k).card : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [chain_zero]
      simpa using hsize
    | succ k ih =>
      intro hk
      have hk' : k < n := hk
      have IH := ih hk'.le
      have hs_le : ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < k), ratio T Q J i ≤ t :=
        le_trans (Finset.sum_le_univ_sum_of_nonneg fun i => ratio_nonneg T Q J i) htail
      have hlarge : N / 2 * Real.exp (-1.39 * t) ≤ ((chain T Q J k).card : ℝ) := by
        refine le_trans ?_ IH
        have : Real.exp (-1.39 * t) ≤ Real.exp (-1.39 *
            ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < k), ratio T Q J i) :=
          Real.exp_le_exp.2 (by linarith)
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have hpos : (0 : ℝ) < (chain T Q J k).card := lt_of_lt_of_le (by positivity) hlarge
      have hne := hpos.ne'
      have hhalf : ratio T Q J ⟨k, hk'⟩ ≤ 1 / 2 := by
        by_cases hi : (⟨k, hk'⟩ : Fin n) ∈ J
        · rw [ratio_eq_zero_of_mem T Q hi]
          norm_num
        · have hnot := hcon ⟨k, hk'⟩ hi
          have hce : core T Q J ⟨k, hk'⟩ = chain T Q J k := (chain_eq_core T Q hi).symm
          unfold HeavyC at hnot
          rw [hce] at hnot
          have h1 : ((Q ⟨k, hk'⟩ ∩ chain T Q J k).card : ℝ) ≤ (chain T Q J k).card / 2 := by
            by_contra h2
            exact hnot ⟨hlarge, not_le.1 h2⟩
          rw [ratio_mk, div_le_iff₀ hpos]
          linarith
      have hcard : ((chain T Q J (k + 1)).card : ℝ) =
          (chain T Q J k).card * (1 - ratio T Q J ⟨k, hk'⟩) := by
        rw [chain_succ T Q J hk', ratio_mk, Finset.inter_comm]
        have h1 : ((chain T Q J k \ Q ⟨k, hk'⟩).card : ℝ) +
            ((chain T Q J k ∩ Q ⟨k, hk'⟩).card : ℝ) = (chain T Q J k).card := by
          exact_mod_cast Finset.card_sdiff_add_card_inter (chain T Q J k) (Q ⟨k, hk'⟩)
        have hc : ((chain T Q J k).card : ℝ) *
            (((chain T Q J k ∩ Q ⟨k, hk'⟩).card : ℝ) / (chain T Q J k).card) =
            (chain T Q J k ∩ Q ⟨k, hk'⟩).card := by
          field_simp
        rw [mul_sub, mul_one, hc]
        linarith
      rw [filter_lt_succ hk', Finset.sum_insert (notMem_filter_lt hk'), hcard]
      have hexp := exp_neg_le_one_sub (ratio_nonneg T Q J ⟨k, hk'⟩) hhalf
      calc N / 2 * Real.exp (-1.39 * (ratio T Q J ⟨k, hk'⟩ +
            ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < k), ratio T Q J i))
          = (N / 2 * Real.exp (-1.39 * ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < k),
              ratio T Q J i)) * Real.exp (-1.39 * ratio T Q J ⟨k, hk'⟩) := by
            rw [mul_add, Real.exp_add]
            ring
        _ ≤ (chain T Q J k).card * (1 - ratio T Q J ⟨k, hk'⟩) :=
            mul_le_mul IH hexp (Real.exp_pos _).le hpos.le
  have hfin := key n le_rfl
  rw [chain_last] at hfin
  have hsum : ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < n), ratio T Q J i =
      ∑ i, ratio T Q J i := by
    congr 1
    ext i
    simp
  rw [hsum] at hfin
  have h1 : Real.exp (-1.39 * t) ≤ Real.exp (-1.39 * ∑ i, ratio T Q J i) :=
    Real.exp_le_exp.2 (by linarith)
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ N / 2 by positivity)
  linarith

/-- **Step 1.** If for every set `J` of at most `r` indices some step outside `J` is heavy, then
there is a set `H` of `r + 1` indices all of whose steps are heavy. -/
theorem exists_heavy_family (T : Finset Y) (Q : Fin n → Finset Y) (m : ℝ) (r : ℕ)
    (hex : ∀ J : Finset (Fin n), J.card ≤ r → ∃ k, k ∉ J ∧ HeavyC T Q m J k) :
    ∃ H : Finset (Fin n), H.card = r + 1 ∧ ∀ h ∈ H, HeavyC T Q m H h := by
  classical
  have key : ∀ s, s ≤ r + 1 → ∃ J : Finset (Fin n), J.card = s ∧
      (∀ k, k ∉ J → (∃ j ∈ J, j < k) → ¬ HeavyC T Q m J k) ∧ ∀ h ∈ J, HeavyC T Q m J h := by
    intro s
    induction s with
    | zero => exact fun _ => ⟨∅, rfl, by simp, by simp⟩
    | succ s ih =>
      intro hs
      obtain ⟨J, hJc, hI1, hI2⟩ := ih (by omega)
      obtain ⟨k₀, hk₀J, hk₀⟩ := hex J (by omega)
      have hne : (univ.filter (fun k : Fin n => k ∉ J ∧ HeavyC T Q m J k)).Nonempty :=
        ⟨k₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk₀J, hk₀⟩⟩
      obtain ⟨hhJ, hhH⟩ := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
      have hmax : ∀ k, k ∉ J → HeavyC T Q m J k →
          k ≤ (univ.filter (fun k : Fin n => k ∉ J ∧ HeavyC T Q m J k)).max' hne :=
        fun k hk hk' => Finset.le_max' _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk, hk'⟩)
      generalize (univ.filter (fun k : Fin n => k ∉ J ∧ HeavyC T Q m J k)).max' hne = h
        at hhJ hhH hmax
      have hlt : ∀ j ∈ J, h < j := by
        intro j hj
        by_contra hcon
        have hjh : j < h := lt_of_le_of_ne (not_lt.1 hcon) (fun e => hhJ (e ▸ hj))
        exact hI1 h hhJ ⟨j, hj, hjh⟩ hhH
      refine ⟨insert h J, by rw [Finset.card_insert_of_notMem hhJ, hJc], ?_, ?_⟩
      · rintro k hk ⟨j, hj, hjk⟩ hheavy
        rw [Finset.mem_insert, not_or] at hk
        have hhk : h < k := by
          rcases Finset.mem_insert.1 hj with hj' | hj'
          · exact hj' ▸ hjk
          · exact (hlt j hj').trans hjk
        unfold HeavyC at hheavy
        rw [core_insert_of_lt T Q J hhk] at hheavy
        exact absurd (hmax k hk.2 hheavy) (not_le.2 hhk)
      · intro h' hh'
        rcases Finset.mem_insert.1 hh' with hh'' | hh'J
        · subst hh''
          unfold HeavyC
          rw [core_insert_self]
          exact hhH
        · unfold HeavyC
          rw [core_insert_of_lt T Q J (hlt h' hh'J)]
          exact hI2 h' hh'J
  obtain ⟨H, hH, -, hH2⟩ := key (r + 1) le_rfl
  exact ⟨H, hH, hH2⟩

end Chain

/- ### The tail event -/

section Tail

variable {Ω Y : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq Y] {n : ℕ}

/-- The sets chosen by the tuple `w`. -/
def conf (P : Fin n → Ω → Finset Y) (w : Fin n → Ω) : Fin n → Finset Y :=
  fun j => P j (w j)

omit [Fintype Ω] [DecidableEq Ω] in
theorem chain_conf_update (T : Finset Y) (P : Fin n → Ω → Finset Y) {J : Finset (Fin n)}
    {i₀ : Fin n} (hi₀ : i₀ ∉ J) (w : Fin n → Ω) (x : Ω) {k : ℕ} (hk : k ≤ i₀) :
    chain T (conf P (Function.update w i₀ x)) J k = chain T (conf P w) J k := by
  unfold chain
  congr 1
  refine Finset.biUnion_congr rfl fun j hj => ?_
  rw [Finset.mem_filter] at hj
  have hne : j ≠ i₀ := by
    rintro rfl
    rcases hj.2 with hj | hj
    · exact hi₀ hj
    · omega
  simp only [conf, Function.update_of_ne hne]

omit [Fintype Ω] [DecidableEq Ω] in
theorem ratio_conf_update (T : Finset Y) (P : Fin n → Ω → Finset Y) {J : Finset (Fin n)}
    {i₀ : Fin n} (hi₀ : i₀ ∉ J) (w : Fin n → Ω) (x : Ω) {i : Fin n} (hi : i < i₀) :
    ratio T (conf P (Function.update w i₀ x)) J i = ratio T (conf P w) J i := by
  unfold ratio
  rw [chain_conf_update T P hi₀ w x (show (i : ℕ) ≤ i₀ from le_of_lt hi)]
  simp only [conf, Function.update_of_ne hi.ne]

omit [Fintype Ω] [DecidableEq Ω] in
theorem ratio_conf_update_self (T : Finset Y) (P : Fin n → Ω → Finset Y) {J : Finset (Fin n)}
    {i₀ : Fin n} (hi₀ : i₀ ∉ J) (w : Fin n → Ω) (x : Ω) :
    ratio T (conf P (Function.update w i₀ x)) J i₀ =
      ((P i₀ x ∩ chain T (conf P w) J i₀).card : ℝ) / (chain T (conf P w) J i₀).card := by
  unfold ratio
  rw [chain_conf_update T P hi₀ w x le_rfl]
  simp only [conf, Function.update_self]

/-- In every fibre of a coordinate outside `J`, the mean proportion removed is at most `μ`. -/
theorem sum_fiber_ratio_le (S : Finset (Fin n → Ω)) (P : Fin n → Ω → Finset Y) (T : Finset Y)
    {J : Finset (Fin n)} {i₀ : Fin n} (hi₀ : i₀ ∉ J) (μ : ℝ) (hμ : 0 ≤ μ)
    (hS1 : ∀ w ∈ S, ∀ y ∈ T,
      (((fiber S i₀ w).filter (fun x => y ∈ P i₀ x)).card : ℝ) ≤ μ * (fiber S i₀ w).card)
    (w : Fin n → Ω) (hw : w ∈ S) :
    ∑ x ∈ fiber S i₀ w, ratio T (conf P (Function.update w i₀ x)) J i₀ ≤
      μ * (fiber S i₀ w).card := by
  simp only [ratio_conf_update_self T P hi₀ w]
  have hDT : chain T (conf P w) J i₀ ⊆ T := Finset.sdiff_subset
  generalize chain T (conf P w) J i₀ = D at hDT
  rw [← Finset.sum_div]
  by_cases hD0 : D.card = 0
  · rw [hD0, Nat.cast_zero, div_zero]
    exact mul_nonneg hμ (Nat.cast_nonneg _)
  · have hDpos : (0 : ℝ) < D.card := by exact_mod_cast Nat.pos_of_ne_zero hD0
    rw [div_le_iff₀ hDpos]
    have h1 : ∀ x, ((P i₀ x ∩ D).card : ℝ) = ∑ y ∈ D, if y ∈ P i₀ x then (1 : ℝ) else 0 := by
      intro x
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm]
    calc ∑ x ∈ fiber S i₀ w, ((P i₀ x ∩ D).card : ℝ)
        = ∑ x ∈ fiber S i₀ w, ∑ y ∈ D, if y ∈ P i₀ x then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun x _ => h1 x
      _ = ∑ y ∈ D, ∑ x ∈ fiber S i₀ w, if y ∈ P i₀ x then (1 : ℝ) else 0 := Finset.sum_comm
      _ = ∑ y ∈ D, (((fiber S i₀ w).filter (fun x => y ∈ P i₀ x)).card : ℝ) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_boole]
      _ ≤ ∑ y ∈ D, μ * (fiber S i₀ w).card :=
          Finset.sum_le_sum fun y hy => hS1 w hw y (hDT hy)
      _ = μ * (fiber S i₀ w).card * D.card := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring

theorem exp_mul_le_of_mem_Icc {s ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    Real.exp (s * ρ) ≤ 1 + (Real.exp s - 1) * ρ := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ s)
    (show (0 : ℝ) ≤ 1 - ρ by linarith) hρ0 (by ring)
  have harg : (1 - ρ) • (0 : ℝ) + ρ • s = s * ρ := by
    simp only [smul_eq_mul]
    ring
  rw [harg] at hconv
  simp only [smul_eq_mul, Real.exp_zero] at hconv
  linarith

/-- The exponential moment of the sum of the first `k` proportions. -/
theorem sum_exp_ratio_le (S : Finset (Fin n → Ω)) (P : Fin n → Ω → Finset Y) (T : Finset Y)
    (J : Finset (Fin n)) (μ s : ℝ) (hμ : 0 ≤ μ) (hs : 0 ≤ s)
    (hS1 : ∀ i, ∀ w ∈ S, ∀ y ∈ T,
      (((fiber S i w).filter (fun x => y ∈ P i x)).card : ℝ) ≤ μ * (fiber S i w).card) :
    ∀ k, k ≤ n →
      ∑ w ∈ S, Real.exp (s * ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < k),
        ratio T (conf P w) J i) ≤ (1 + (Real.exp s - 1) * μ) ^ k * S.card := by
  have hes : 0 ≤ Real.exp s - 1 := by linarith [Real.one_le_exp hs]
  have hc1 : 1 ≤ 1 + (Real.exp s - 1) * μ := by nlinarith
  have hc0 : 0 ≤ 1 + (Real.exp s - 1) * μ := by linarith
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have hk' : k < n := hk
    have IH := ih hk'.le
    have hZ0 : ∀ w : Fin n → Ω, 0 ≤ Real.exp (s * ∑ i ∈ univ.filter
        (fun i : Fin n => (i : ℕ) < k), ratio T (conf P w) J i) := fun w => (Real.exp_pos _).le
    have hstep : ∀ w : Fin n → Ω, Real.exp (s * ∑ i ∈ univ.filter
        (fun i : Fin n => (i : ℕ) < k + 1), ratio T (conf P w) J i) =
        Real.exp (s * ratio T (conf P w) J ⟨k, hk'⟩) * Real.exp (s * ∑ i ∈ univ.filter
          (fun i : Fin n => (i : ℕ) < k), ratio T (conf P w) J i) := by
      intro w
      rw [filter_lt_succ hk', Finset.sum_insert (notMem_filter_lt hk'), mul_add, Real.exp_add]
    simp only [hstep]
    have hbound : ∑ w ∈ S, Real.exp (s * ratio T (conf P w) J ⟨k, hk'⟩) *
        Real.exp (s * ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < k),
          ratio T (conf P w) J i) ≤
        (1 + (Real.exp s - 1) * μ) * ∑ w ∈ S, Real.exp (s * ∑ i ∈ univ.filter
          (fun i : Fin n => (i : ℕ) < k), ratio T (conf P w) J i) := by
      by_cases hi : (⟨k, hk'⟩ : Fin n) ∈ J
      · have : ∀ w : Fin n → Ω, Real.exp (s * ratio T (conf P w) J ⟨k, hk'⟩) = 1 := fun w => by
          rw [ratio_eq_zero_of_mem T (conf P w) hi, mul_zero, Real.exp_zero]
        simp only [this, one_mul]
        exact le_mul_of_one_le_left (Finset.sum_nonneg fun w _ => hZ0 w) hc1
      · have hA := sum_mul_le_of_fiber_le S ⟨k, hk'⟩
          (fun w => Real.exp (s * ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < k),
            ratio T (conf P w) J i))
          (fun w => ratio T (conf P w) J ⟨k, hk'⟩) μ hZ0
          (fun w x => by
            congr 2
            refine Finset.sum_congr rfl fun i hi' => ?_
            exact ratio_conf_update T P hi w x (Finset.mem_filter.1 hi').2)
          (fun w hw => sum_fiber_ratio_le S P T hi μ hμ (hS1 ⟨k, hk'⟩) w hw)
        calc ∑ w ∈ S, Real.exp (s * ratio T (conf P w) J ⟨k, hk'⟩) *
              Real.exp (s * ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < k),
                ratio T (conf P w) J i)
            ≤ ∑ w ∈ S, (Real.exp (s * ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < k),
                ratio T (conf P w) J i) + (Real.exp s - 1) *
                (Real.exp (s * ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < k),
                  ratio T (conf P w) J i) * ratio T (conf P w) J ⟨k, hk'⟩)) := by
              refine Finset.sum_le_sum fun w _ => ?_
              have h1 := exp_mul_le_of_mem_Icc (s := s) (ratio_nonneg T (conf P w) J ⟨k, hk'⟩)
                (ratio_le_one T (conf P w) J ⟨k, hk'⟩)
              have h2 := mul_le_mul_of_nonneg_right h1 (hZ0 w)
              linarith
          _ = ∑ w ∈ S, Real.exp (s * ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < k),
                ratio T (conf P w) J i) + (Real.exp s - 1) *
                ∑ w ∈ S, Real.exp (s * ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < k),
                  ratio T (conf P w) J i) * ratio T (conf P w) J ⟨k, hk'⟩ := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]
          _ ≤ ∑ w ∈ S, Real.exp (s * ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < k),
                ratio T (conf P w) J i) + (Real.exp s - 1) *
                (μ * ∑ w ∈ S, Real.exp (s * ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < k),
                  ratio T (conf P w) J i)) := by
              gcongr
          _ = (1 + (Real.exp s - 1) * μ) * ∑ w ∈ S, Real.exp (s * ∑ i ∈ univ.filter
                (fun i : Fin n => (i : ℕ) < k), ratio T (conf P w) J i) := by
              ring
    calc ∑ w ∈ S, Real.exp (s * ratio T (conf P w) J ⟨k, hk'⟩) *
          Real.exp (s * ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < k),
            ratio T (conf P w) J i)
        ≤ (1 + (Real.exp s - 1) * μ) * ∑ w ∈ S, Real.exp (s * ∑ i ∈ univ.filter
          (fun i : Fin n => (i : ℕ) < k), ratio T (conf P w) J i) := hbound
      _ ≤ (1 + (Real.exp s - 1) * μ) * ((1 + (Real.exp s - 1) * μ) ^ k * S.card) :=
          mul_le_mul_of_nonneg_left IH hc0
      _ = (1 + (Real.exp s - 1) * μ) ^ (k + 1) * S.card := by ring

/-- **Tail event.** The proportions removed along the chain of `J` add up to more than `t` for
at most the proportion `(e μ n / t) ^ t` of the tuples. -/
theorem card_tail_le (S : Finset (Fin n → Ω)) (P : Fin n → Ω → Finset Y) (T : Finset Y)
    (J : Finset (Fin n)) (μ t : ℝ) (hn : 1 ≤ n) (hμ : 0 < μ) (ht : μ * n ≤ t)
    (hS1 : ∀ i, ∀ w ∈ S, ∀ y ∈ T,
      (((fiber S i w).filter (fun x => y ∈ P i x)).card : ℝ) ≤ μ * (fiber S i w).card) :
    ((S.filter (fun w => t < ∑ i, ratio T (conf P w) J i)).card : ℝ) ≤
      (Real.exp 1 * μ * n / t) ^ t * S.card := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < μ * n := mul_pos hμ hn0
  have ht0 : 0 < t := lt_of_lt_of_le ha ht
  have hμ' := hμ.ne'
  have hn' := hn0.ne'
  have ht' := ht0.ne'
  have hs0 : 0 ≤ Real.log (t / (μ * n)) := Real.log_nonneg ((one_le_div ha).2 ht)
  have hes : Real.exp (Real.log (t / (μ * n))) = t / (μ * n) := Real.exp_log (div_pos ht0 ha)
  have hrpow : (Real.exp 1 * μ * n / t) ^ t =
      Real.exp (t - Real.log (t / (μ * n)) * t) := by
    have hpos : 0 < Real.exp 1 * μ * n / t := by positivity
    have hlog : Real.log (Real.exp 1 * μ * n / t) = 1 - Real.log (t / (μ * n)) := by
      rw [show Real.exp 1 * μ * n / t = Real.exp 1 / (t / (μ * n)) by field_simp,
        Real.log_div (Real.exp_pos 1).ne' (div_pos ht0 ha).ne', Real.log_exp]
    rw [Real.rpow_def_of_pos hpos, hlog]
    congr 1
    ring
  rw [hrpow]
  generalize Real.log (t / (μ * n)) = s at hs0 hes
  have hM := sum_exp_ratio_le S P T J μ s hμ.le hs0 hS1 n le_rfl
  have hsum : ∀ w : Fin n → Ω, ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < n),
      ratio T (conf P w) J i = ∑ i, ratio T (conf P w) J i := by
    intro w
    congr 1
    ext i
    simp
  simp only [hsum] at hM
  have hpow : (1 + (Real.exp s - 1) * μ) ^ n ≤ Real.exp (t - μ * n) := by
    have h1 : 1 + (Real.exp s - 1) * μ ≤ Real.exp ((Real.exp s - 1) * μ) := by
      have := Real.add_one_le_exp ((Real.exp s - 1) * μ)
      linarith
    have h0 : 0 ≤ 1 + (Real.exp s - 1) * μ := by
      have : 1 ≤ Real.exp s := Real.one_le_exp hs0
      nlinarith
    calc (1 + (Real.exp s - 1) * μ) ^ n ≤ Real.exp ((Real.exp s - 1) * μ) ^ n :=
          pow_le_pow_left₀ h0 h1 n
      _ = Real.exp (n * ((Real.exp s - 1) * μ)) := (Real.exp_nat_mul _ n).symm
      _ = Real.exp (t - μ * n) := by
          congr 1
          rw [hes]
          field_simp
  have hmarkov : ((S.filter (fun w => t < ∑ i, ratio T (conf P w) J i)).card : ℝ) *
      Real.exp (s * t) ≤ ∑ w ∈ S, Real.exp (s * ∑ i, ratio T (conf P w) J i) := by
    calc ((S.filter (fun w => t < ∑ i, ratio T (conf P w) J i)).card : ℝ) * Real.exp (s * t)
        = ∑ w ∈ S.filter (fun w => t < ∑ i, ratio T (conf P w) J i), Real.exp (s * t) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ S.filter (fun w => t < ∑ i, ratio T (conf P w) J i),
            Real.exp (s * ∑ i, ratio T (conf P w) J i) := by
          refine Finset.sum_le_sum fun w hw => Real.exp_le_exp.2 ?_
          exact mul_le_mul_of_nonneg_left (Finset.mem_filter.1 hw).2.le hs0
      _ ≤ ∑ w ∈ S, Real.exp (s * ∑ i, ratio T (conf P w) J i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun w _ _ => (Real.exp_pos _).le
  have hE : (0 : ℝ) < Real.exp (s * t) := Real.exp_pos _
  have hexp : Real.exp (t - μ * n) ≤ Real.exp (t - s * t) * Real.exp (s * t) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  refine le_of_mul_le_mul_right ?_ hE
  calc ((S.filter (fun w => t < ∑ i, ratio T (conf P w) J i)).card : ℝ) * Real.exp (s * t)
      ≤ (1 + (Real.exp s - 1) * μ) ^ n * S.card := hmarkov.trans hM
    _ ≤ Real.exp (t - μ * n) * S.card := mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
    _ ≤ Real.exp (t - s * t) * Real.exp (s * t) * S.card :=
        mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg _)
    _ = Real.exp (t - s * t) * S.card * Real.exp (s * t) := by ring

end Tail

/- ### The lemma -/

section Main

variable {Ω Y : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq Y] {n : ℕ}

omit [Fintype Ω] [DecidableEq Ω] in
theorem dset_eq_core (P : Fin n → Ω → Finset Y) (T : Finset Y) (H : Finset (Fin n))
    (h : Fin n) (w : Fin n → Ω) :
    dset P H (fun h w => T \ (univ.filter (fun j : Fin n => j ∉ H ∧ j < h)).biUnion (conf P w))
      h w = core T (conf P w) H h := by
  unfold dset core
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_erase, conf]
  constructor
  · rintro ⟨⟨hyT, h1⟩, h2⟩
    refine ⟨hyT, ?_⟩
    rintro ⟨j, ⟨hjh, hj⟩, hyj⟩
    by_cases hjH : j ∈ H
    · exact h2 ⟨j, ⟨hjh, hjH⟩, hyj⟩
    · rcases hj with hj | hj
      · exact hjH hj
      · exact h1 ⟨j, ⟨hjH, hj⟩, hyj⟩
  · rintro ⟨hyT, h1⟩
    refine ⟨⟨hyT, ?_⟩, ?_⟩
    · rintro ⟨j, ⟨-, hj⟩, hyj⟩
      exact h1 ⟨j, ⟨hj.ne, Or.inr hj⟩, hyj⟩
    · rintro ⟨j, ⟨hjh, hjH⟩, hyj⟩
      exact h1 ⟨j, ⟨hjh, Or.inl hjH⟩, hyj⟩

open scoped Classical in
/-- **Lemma K′, counting form.** Let `S` be a set of tuples `w : Fin n → Ω`; the tuple `w`
chooses the sets `P i (w i)`. Assume that for every coordinate `i` and every fibre of `i` in `S`:

* `hS1`: every `y ∈ T` lies in `P i x` for at most the proportion `μ` of the values `x`;
* `hS2`: the sets `P i (w i) ∩ T` have at most `β` elements;
* `hS3`: for every `C ⊆ T` with at least `N / 2 * exp (-1.39 t)` elements, `P i x` contains more
  than the proportion `η₂` of `C` for at most the proportion `κ` of the values `x`.

If `T` keeps at least `N / 2` elements when `r` of the sets are removed (`hT`), then the
proportion of the tuples in `S` for which fewer than `N / 2 * exp (-1.39 t)` elements of `T` lie
outside all chosen sets is at most `(n κ) ^ (r + 1) + (r + 1) n ^ r (e μ n / t) ^ t`. -/
theorem card_few_survivors_le (hn : 1 ≤ n) (r : ℕ) (S : Finset (Fin n → Ω))
    (P : Fin n → Ω → Finset Y) (T : Finset Y) (N μ κ β η₂ t : ℝ)
    (hN : 0 < N) (hμ : 0 < μ) (hκ : 0 ≤ κ) (hη₂ : 0 ≤ η₂) (hη₂' : η₂ ≤ 1 / 4)
    (hη₂r : 2 * ((r : ℝ) + 1) * η₂ ≤ 1) (ht : μ * n ≤ t)
    (hT : N / 2 + r * β ≤ T.card)
    (hS1 : ∀ i, ∀ w ∈ S, ∀ y ∈ T,
      (((fiber S i w).filter (fun x => y ∈ P i x)).card : ℝ) ≤ μ * (fiber S i w).card)
    (hS2 : ∀ i, ∀ w ∈ S, ((P i (w i) ∩ T).card : ℝ) ≤ β)
    (hS3 : ∀ i, ∀ w ∈ S, ∀ C ⊆ T, N / 2 * Real.exp (-1.39 * t) ≤ (C.card : ℝ) →
      (((fiber S i w).filter (fun x => η₂ * C.card < ((P i x ∩ C).card : ℝ))).card : ℝ) ≤
        κ * (fiber S i w).card) :
    ((S.filter (fun w => ((T \ univ.biUnion (fun i => P i (w i))).card : ℝ) <
        N / 2 * Real.exp (-1.39 * t))).card : ℝ) ≤
      ((n * κ) ^ (r + 1) + (r + 1) * n ^ r * (Real.exp 1 * μ * n / t) ^ t) * S.card := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht0 : 0 < t := lt_of_lt_of_le (mul_pos hμ hn0) ht
  have htb0 : 0 ≤ (Real.exp 1 * μ * n / t) ^ t := by positivity
  generalize htb : (Real.exp 1 * μ * n / t) ^ t = tb at htb0
  have htail := fun J : Finset (Fin n) => card_tail_le S P T J μ t hn hμ ht hS1
  rw [htb] at htail
  generalize hm : N / 2 * Real.exp (-1.39 * t) = m at hS3
  -- every bad tuple fails a tail event or has `r + 1` heavy steps
  have hcover : S.filter (fun w => ((T \ univ.biUnion (fun i => P i (w i))).card : ℝ) < m) ⊆
      ((range (r + 1)).biUnion (fun j => (powersetCard j (univ : Finset (Fin n))).biUnion
        (fun J => S.filter (fun w => t < ∑ i, ratio T (conf P w) J i)))) ∪
      ((powersetCard (r + 1) (univ : Finset (Fin n))).biUnion
        (fun H => S.filter (fun w => ∀ h ∈ H, HeavyC T (conf P w) m H h))) := by
    intro w hw
    rw [Finset.mem_filter] at hw
    by_cases hfail : ∃ J : Finset (Fin n), J.card ≤ r ∧ t < ∑ i, ratio T (conf P w) J i
    · obtain ⟨J, hJ, hJt⟩ := hfail
      exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨J.card,
        Finset.mem_range.2 (by omega), Finset.mem_biUnion.2 ⟨J,
          Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩,
          Finset.mem_filter.2 ⟨hw.1, hJt⟩⟩⟩)
    · push Not at hfail
      have hβ : 0 ≤ β := le_trans (Nat.cast_nonneg _) (hS2 ⟨0, hn⟩ w hw.1)
      have hsize : ∀ J : Finset (Fin n), J.card ≤ r →
          N / 2 ≤ ((T \ J.biUnion (conf P w)).card : ℝ) := by
        intro J hJ
        have h2 : T ⊆ (T \ J.biUnion (conf P w)) ∪ J.biUnion (fun j => P j (w j) ∩ T) := by
          intro y hy
          by_cases hyU : y ∈ J.biUnion (conf P w)
          · obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.1 hyU
            exact Finset.mem_union_right _
              (Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_inter.2 ⟨hyj, hy⟩⟩)
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hy, hyU⟩)
        have h3 := ((Finset.card_le_card h2).trans (Finset.card_union_le _ _)).trans
          (Nat.add_le_add_left Finset.card_biUnion_le _)
        have h4 : (T.card : ℝ) ≤ ((T \ J.biUnion (conf P w)).card : ℝ) +
            ∑ j ∈ J, ((P j (w j) ∩ T).card : ℝ) := by
          exact_mod_cast h3
        have h5 : ∑ j ∈ J, ((P j (w j) ∩ T).card : ℝ) ≤ r * β := by
          calc ∑ j ∈ J, ((P j (w j) ∩ T).card : ℝ) ≤ ∑ j ∈ J, β :=
                Finset.sum_le_sum fun j _ => hS2 j w hw.1
            _ = J.card * β := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ r * β := mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) hβ
        linarith
      obtain ⟨H, hH, hHheavy⟩ := exists_heavy_family T (conf P w) m r (fun J hJ => by
        have := exists_heavyC_of_tail T (conf P w) J N t hN (hsize J hJ) (hfail J hJ)
          (by rw [hm]; exact hw.2)
        rwa [hm] at this)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨H,
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hH⟩,
        Finset.mem_filter.2 ⟨hw.1, hHheavy⟩⟩)
  have h1 := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  -- the tail events
  have htailcard : ((((range (r + 1)).biUnion (fun j =>
      (powersetCard j (univ : Finset (Fin n))).biUnion
        (fun J => S.filter (fun w => t < ∑ i, ratio T (conf P w) J i)))).card : ℕ) : ℝ) ≤
      (r + 1) * n ^ r * tb * S.card := by
    have h2 : ∀ j ∈ range (r + 1), ((((powersetCard j (univ : Finset (Fin n))).biUnion
        (fun J => S.filter (fun w => t < ∑ i, ratio T (conf P w) J i))).card : ℕ) : ℝ) ≤
        (n : ℝ) ^ r * (tb * S.card) := by
      intro j hj
      have h3 := (Nat.cast_le (α := ℝ)).2 (Finset.card_biUnion_le
        (s := powersetCard j (univ : Finset (Fin n)))
        (t := fun J => S.filter (fun w => t < ∑ i, ratio T (conf P w) J i)))
      push_cast at h3
      have h4 : (n.choose j : ℝ) ≤ (n : ℝ) ^ r := by
        have h5 : (n.choose j : ℝ) ≤ (n : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow n j
        have h6 : (n : ℝ) ^ j ≤ (n : ℝ) ^ r :=
          pow_le_pow_right₀ (by exact_mod_cast hn) (by have := Finset.mem_range.1 hj; omega)
        exact h5.trans h6
      calc _ ≤ ∑ J ∈ powersetCard j (univ : Finset (Fin n)),
            ((S.filter (fun w => t < ∑ i, ratio T (conf P w) J i)).card : ℝ) := h3
        _ ≤ ∑ J ∈ powersetCard j (univ : Finset (Fin n)), tb * S.card :=
            Finset.sum_le_sum fun J _ => htail J
        _ = (n.choose j : ℝ) * (tb * S.card) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ r * (tb * S.card) := mul_le_mul_of_nonneg_right h4 (by positivity)
    have h7 := (Nat.cast_le (α := ℝ)).2 (Finset.card_biUnion_le (s := range (r + 1))
      (t := fun j => (powersetCard j (univ : Finset (Fin n))).biUnion
        (fun J => S.filter (fun w => t < ∑ i, ratio T (conf P w) J i))))
    push_cast at h7
    refine h7.trans ((Finset.sum_le_sum h2).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  -- the heavy families
  have hheavycard : ((((powersetCard (r + 1) (univ : Finset (Fin n))).biUnion
      (fun H => S.filter (fun w => ∀ h ∈ H, HeavyC T (conf P w) m H h))).card : ℕ) : ℝ) ≤
      (n * κ) ^ (r + 1) * S.card := by
    have h2 : ∀ H ∈ powersetCard (r + 1) (univ : Finset (Fin n)),
        ((S.filter (fun w => ∀ h ∈ H, HeavyC T (conf P w) m H h)).card : ℝ) ≤
          (r + 1).factorial * κ ^ (r + 1) * S.card := by
      intro H hH
      have hHc := (Finset.mem_powersetCard.1 hH).2
      have hQ := card_forall_heavyAt_le P T m η₂ κ hκ hη₂ hη₂' (r + 1) H hHc
        (by push_cast; exact hη₂r) S
        (fun h w => T \ (univ.filter (fun j : Fin n => j ∉ H ∧ j < h)).biUnion (conf P w))
        (fun h w => Finset.sdiff_subset)
        (fun h _ i hi w x => by
          congr 1
          refine Finset.biUnion_congr rfl fun j hj => ?_
          have hne : j ≠ i := fun e => (Finset.mem_filter.1 hj).2.1 (by rw [e]; exact hi)
          simp only [conf, Function.update_of_ne hne])
        (fun i _ w hw C hC hmC => hS3 i w hw C hC hmC)
      refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) hQ
      intro w hw
      rw [Finset.mem_filter] at hw ⊢
      refine ⟨hw.1, fun h hh => ?_⟩
      have := hw.2 h hh
      unfold HeavyC at this
      unfold HeavyAt
      rw [dset_eq_core]
      exact this
    have h3 := (Nat.cast_le (α := ℝ)).2 (Finset.card_biUnion_le
      (s := powersetCard (r + 1) (univ : Finset (Fin n)))
      (t := fun H => S.filter (fun w => ∀ h ∈ H, HeavyC T (conf P w) m H h)))
    push_cast at h3
    have h4 : (n.choose (r + 1) : ℝ) * (r + 1).factorial ≤ (n : ℝ) ^ (r + 1) := by
      have h5 := Nat.descFactorial_le_pow n (r + 1)
      rw [Nat.descFactorial_eq_factorial_mul_choose] at h5
      have h6 : (((r + 1).factorial * n.choose (r + 1) : ℕ) : ℝ) ≤ ((n ^ (r + 1) : ℕ) : ℝ) :=
        Nat.cast_le.2 h5
      push_cast at h6
      linarith
    calc _ ≤ ∑ H ∈ powersetCard (r + 1) (univ : Finset (Fin n)),
          ((S.filter (fun w => ∀ h ∈ H, HeavyC T (conf P w) m H h)).card : ℝ) := h3
      _ ≤ ∑ H ∈ powersetCard (r + 1) (univ : Finset (Fin n)),
          ((r + 1).factorial * κ ^ (r + 1) * S.card : ℝ) := Finset.sum_le_sum h2
      _ = ((n.choose (r + 1) : ℝ) * (r + 1).factorial) * (κ ^ (r + 1) * S.card) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
      _ ≤ (n : ℝ) ^ (r + 1) * (κ ^ (r + 1) * S.card) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (n * κ) ^ (r + 1) * S.card := by
          rw [mul_pow]
          ring
  have h8 : ((S.filter (fun w => ((T \ univ.biUnion (fun i => P i (w i))).card : ℝ) < m)).card :
      ℝ) ≤ (r + 1) * n ^ r * tb * S.card + (n * κ) ^ (r + 1) * S.card := by
    have h9 := (Nat.cast_le (α := ℝ)).2 h1
    push_cast at h9
    linarith
  linarith

open scoped Classical in
/-- **Lemma K′** with the parameters of `KILL_COUNTING.md`: `T` has at least `(1 - a η₀) N`
elements, every chosen set has at most `η₀ N` elements in `T`, and `(a + r) η₀ ≤ 1 / 2`. -/
theorem card_few_survivors_le_of_param (hn : 1 ≤ n) (r : ℕ) (S : Finset (Fin n → Ω))
    (P : Fin n → Ω → Finset Y) (T : Finset Y) (N μ κ η₀ a η₂ t : ℝ)
    (hN : 0 < N) (hμ : 0 < μ) (hκ : 0 ≤ κ) (hη₂ : 0 ≤ η₂) (hη₂' : η₂ ≤ 1 / 4)
    (hη₂r : 2 * ((r : ℝ) + 1) * η₂ ≤ 1) (ht : μ * n ≤ t)
    (hη₀ : (a + r) * η₀ ≤ 1 / 2) (hT : (1 - a * η₀) * N ≤ T.card)
    (hS1 : ∀ i, ∀ w ∈ S, ∀ y ∈ T,
      (((fiber S i w).filter (fun x => y ∈ P i x)).card : ℝ) ≤ μ * (fiber S i w).card)
    (hS2 : ∀ i, ∀ w ∈ S, ((P i (w i) ∩ T).card : ℝ) ≤ η₀ * N)
    (hS3 : ∀ i, ∀ w ∈ S, ∀ C ⊆ T, N / 2 * Real.exp (-1.39 * t) ≤ (C.card : ℝ) →
      (((fiber S i w).filter (fun x => η₂ * C.card < ((P i x ∩ C).card : ℝ))).card : ℝ) ≤
        κ * (fiber S i w).card) :
    ((S.filter (fun w => ((T \ univ.biUnion (fun i => P i (w i))).card : ℝ) <
        N / 2 * Real.exp (-1.39 * t))).card : ℝ) ≤
      ((n * κ) ^ (r + 1) + (r + 1) * n ^ r * (Real.exp 1 * μ * n / t) ^ t) * S.card := by
  refine card_few_survivors_le hn r S P T N μ κ (η₀ * N) η₂ t hN hμ hκ hη₂ hη₂' hη₂r ht ?_
    hS1 hS2 hS3
  nlinarith [mul_le_mul_of_nonneg_right hη₀ hN.le]

open scoped Classical in
/-- **Lemma K.** The `n` sets are chosen independently: the tuple is uniform on all of
`Fin n → Ω`, and coordinate `i` chooses the set `P (w i)`. -/
theorem card_few_survivors_le_of_independent (hn : 1 ≤ n) (r : ℕ) (P : Ω → Finset Y)
    (T : Finset Y) (N μ κ β η₂ t : ℝ)
    (hN : 0 < N) (hμ : 0 < μ) (hκ : 0 ≤ κ) (hη₂ : 0 ≤ η₂) (hη₂' : η₂ ≤ 1 / 4)
    (hη₂r : 2 * ((r : ℝ) + 1) * η₂ ≤ 1) (ht : μ * n ≤ t)
    (hT : N / 2 + r * β ≤ T.card)
    (hS1 : ∀ y ∈ T, ((univ.filter (fun x => y ∈ P x)).card : ℝ) ≤ μ * Fintype.card Ω)
    (hS2 : ∀ x, ((P x ∩ T).card : ℝ) ≤ β)
    (hS3 : ∀ C ⊆ T, N / 2 * Real.exp (-1.39 * t) ≤ (C.card : ℝ) →
      ((univ.filter (fun x => η₂ * C.card < ((P x ∩ C).card : ℝ))).card : ℝ) ≤
        κ * Fintype.card Ω) :
    ((univ.filter (fun w : Fin n → Ω => ((T \ univ.biUnion (fun i => P (w i))).card : ℝ) <
        N / 2 * Real.exp (-1.39 * t))).card : ℝ) ≤
      ((n * κ) ^ (r + 1) + (r + 1) * n ^ r * (Real.exp 1 * μ * n / t) ^ t) *
        (Fintype.card Ω : ℝ) ^ n := by
  have hfib : ∀ (i : Fin n) (w : Fin n → Ω),
      fiber (univ : Finset (Fin n → Ω)) i w = univ := by
    intro i w
    ext x
    simp [mem_fiber]
  have h := card_few_survivors_le hn r (univ : Finset (Fin n → Ω)) (fun _ => P) T N μ κ β η₂ t
    hN hμ hκ hη₂ hη₂' hη₂r ht hT
    (fun i w _ y hy => by
      rw [hfib, Finset.card_univ]
      exact hS1 y hy)
    (fun i w _ => hS2 (w i))
    (fun i w _ C hC hmC => by
      rw [hfib, Finset.card_univ]
      exact hS3 C hC hmC)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
  push_cast at h
  exact h

/-- **Survival of one element.** If in every fibre of every coordinate the element `y` lies in
the chosen set for at most the proportion `μ` of the values, then `y` lies outside all chosen
sets for at least the proportion `(1 - μ) ^ n` of the tuples. -/
theorem card_forall_notMem_ge (S : Finset (Fin n → Ω)) (P : Fin n → Ω → Finset Y) (y : Y)
    (μ : ℝ) (hμ1 : μ ≤ 1)
    (hS1 : ∀ i, ∀ w ∈ S,
      (((fiber S i w).filter (fun x => y ∈ P i x)).card : ℝ) ≤ μ * (fiber S i w).card) :
    (1 - μ) ^ n * S.card ≤ ((S.filter (fun w => ∀ i, y ∉ P i (w i))).card : ℝ) := by
  have h0 : 0 ≤ 1 - μ := by linarith
  have key : ∀ k, k ≤ n → (1 - μ) ^ k * S.card ≤
      ∑ w ∈ S, if ∀ i : Fin n, (i : ℕ) < k → y ∉ P i (w i) then (1 : ℝ) else 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hk' : k < n := hk
      have IH := ih hk'.le
      have hA := sum_mul_le_of_fiber_le S ⟨k, hk'⟩
        (fun w => if ∀ i : Fin n, (i : ℕ) < k → y ∉ P i (w i) then (1 : ℝ) else 0)
        (fun w => if y ∈ P ⟨k, hk'⟩ (w ⟨k, hk'⟩) then (1 : ℝ) else 0) μ
        (fun w => by split_ifs <;> norm_num)
        (fun w x => by
          have : (∀ i : Fin n, (i : ℕ) < k → y ∉ P i (Function.update w ⟨k, hk'⟩ x i)) ↔
              ∀ i : Fin n, (i : ℕ) < k → y ∉ P i (w i) := by
            refine forall₂_congr fun i hi => ?_
            have hne : i ≠ ⟨k, hk'⟩ := fun e => by
              subst e
              exact lt_irrefl _ hi
            rw [Function.update_of_ne hne]
          simp only [this])
        (fun w hw => by
          simp only [Function.update_self]
          rw [Finset.sum_boole]
          exact hS1 ⟨k, hk'⟩ w hw)
      have hsplit : ∀ w : Fin n → Ω,
          (if ∀ i : Fin n, (i : ℕ) < k + 1 → y ∉ P i (w i) then (1 : ℝ) else 0) =
            (if ∀ i : Fin n, (i : ℕ) < k → y ∉ P i (w i) then (1 : ℝ) else 0) -
            (if ∀ i : Fin n, (i : ℕ) < k → y ∉ P i (w i) then (1 : ℝ) else 0) *
              (if y ∈ P ⟨k, hk'⟩ (w ⟨k, hk'⟩) then (1 : ℝ) else 0) := by
        intro w
        have hiff : (∀ i : Fin n, (i : ℕ) < k + 1 → y ∉ P i (w i)) ↔
            (∀ i : Fin n, (i : ℕ) < k → y ∉ P i (w i)) ∧ y ∉ P ⟨k, hk'⟩ (w ⟨k, hk'⟩) := by
          constructor
          · intro h
            exact ⟨fun i hi => h i (by omega), h ⟨k, hk'⟩ (Nat.lt_succ_self k)⟩
          · rintro ⟨h1, h2⟩ i hi
            by_cases hik : (i : ℕ) < k
            · exact h1 i hik
            · have hi' : i = ⟨k, hk'⟩ := Fin.ext (show (i : ℕ) = k by omega)
              rw [hi']
              exact h2
        by_cases h1 : ∀ i : Fin n, (i : ℕ) < k → y ∉ P i (w i)
        · by_cases h2 : y ∈ P ⟨k, hk'⟩ (w ⟨k, hk'⟩)
          · rw [if_neg (fun h => (hiff.1 h).2 h2), if_pos h1, if_pos h2]
            norm_num
          · rw [if_pos (hiff.2 ⟨h1, h2⟩), if_pos h1, if_neg h2]
            norm_num
        · rw [if_neg (fun h => h1 (hiff.1 h).1), if_neg h1]
          norm_num
      simp only [hsplit]
      rw [Finset.sum_sub_distrib]
      calc (1 - μ) ^ (k + 1) * S.card = (1 - μ) * ((1 - μ) ^ k * S.card) := by ring
        _ ≤ (1 - μ) * ∑ w ∈ S,
            (if ∀ i : Fin n, (i : ℕ) < k → y ∉ P i (w i) then (1 : ℝ) else 0) :=
          mul_le_mul_of_nonneg_left IH h0
        _ ≤ _ := by linarith
  have h := key n le_rfl
  have hiff : ∀ w : Fin n → Ω,
      (∀ i : Fin n, (i : ℕ) < n → y ∉ P i (w i)) ↔ ∀ i, y ∉ P i (w i) :=
    fun w => forall_congr' fun i => by simp
  simp only [hiff] at h
  rwa [Finset.sum_boole] at h

end Main

end Erdos1035Attempt

#print axioms Erdos1035Attempt.sum_mul_le_of_fiber_le
#print axioms Erdos1035Attempt.card_forall_heavyAt_le
#print axioms Erdos1035Attempt.exists_heavyC_of_tail
#print axioms Erdos1035Attempt.exists_heavy_family
#print axioms Erdos1035Attempt.card_tail_le
#print axioms Erdos1035Attempt.card_few_survivors_le
#print axioms Erdos1035Attempt.card_few_survivors_le_of_param
#print axioms Erdos1035Attempt.card_few_survivors_le_of_independent
#print axioms Erdos1035Attempt.card_forall_notMem_ge
