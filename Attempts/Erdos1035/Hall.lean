import FormalConjectures.ErdosProblems.«1035»

/-!
# Two Hall-type lemmas (Lemma H of `POLYNOMIAL_BOUND.md`, Step 6 of `LOG_IMPROVEMENT.md`)

This file proves, in Lean, two deterministic steps that turn conditions on a bipartite graph
into a perfect matching.

* `exists_matching_of_four_conditions` is used in the human-style proof of Theorem R
  (`POLYNOMIAL_BOUND.md`, Step 7).
* `exists_matching_of_second_moment` is used in the human-style proof of Theorem L
  (`LOG_IMPROVEMENT.md`, Step 6): minimum degrees on both sides and a bound on the second
  moment of the centred indicators give a perfect matching.

**This file does not prove Erdős 1035, Theorem R or Theorem L**: the probabilistic parts of those
proofs, which show that the conditions hold, are not formalized.

The first lemma uses the following conditions.

The bipartite graph is given by the sets `C w` of candidates of the places `w : R`. The set `T₀`
is the set of "native" vertices; the vertices outside `T₀` are few.

* `H1`: every place has at least `mstar` candidates in `T₀`;
* `H2`: every vertex is a candidate of at least `dstar` places;
* `H3`: for every `W₀ ⊆ T₀` of size `w0`, at most a quarter of the places have no candidate in
  `W₀`;
* `H4`: every `W ⊆ T₀` with at least a third of the vertices contains a set `W₀` such that fewer
  than `mstar` places have no candidate in `W₀`.
-/

namespace Erdos1035Attempt

open Finset

/-- **Lemma H.** Under the four conditions there is an injection that maps every place to one
of its candidates (a perfect matching, because both sides have the same size). -/
theorem exists_matching_of_four_conditions {R T : Type*} [Fintype R] [Fintype T]
    [DecidableEq R] [DecidableEq T] (C : R → Finset T) (T₀ : Finset T) (mstar dstar w0 : ℕ)
    (hcard : Fintype.card R = Fintype.card T)
    (H1 : ∀ w, mstar ≤ (C w ∩ T₀).card)
    (H2 : ∀ y, dstar ≤ (univ.filter (fun w => y ∈ C w)).card)
    (H3 : ∀ W₀, W₀ ⊆ T₀ → W₀.card = w0 →
      4 * (univ.filter (fun w => Disjoint (C w) W₀)).card ≤ Fintype.card R)
    (H4 : ∀ W, W ⊆ T₀ → Fintype.card R ≤ 3 * W.card →
      ∃ W₀, W₀ ⊆ W ∧ (univ.filter (fun w => Disjoint (C w) W₀)).card < mstar)
    (hforeign : (T₀ᶜ).card ≤ w0) (hw : 2 * w0 ≤ dstar) (hw6 : 6 * w0 ≤ Fintype.card R) :
    ∃ g : R → T, Function.Injective g ∧ ∀ w, g w ∈ C w := by
  rw [← Finset.all_card_le_biUnion_card_iff_exists_injective]
  intro S
  by_contra hS
  rw [not_le] at hS
  -- `NS` is the set of the candidates of the places of `S`, `W` its complement
  obtain ⟨NS, hNS⟩ : ∃ NS, NS = S.biUnion C := ⟨_, rfl⟩
  rw [← hNS] at hS
  obtain ⟨W, hW⟩ : ∃ W, W = NSᶜ := ⟨_, rfl⟩
  have hN : Fintype.card T = NS.card + W.card := by
    rw [hW, Finset.card_compl]
    have := Finset.card_le_univ NS
    omega
  have hSle : S.card ≤ Fintype.card R := Finset.card_le_univ S
  have hCsub : ∀ w ∈ S, C w ⊆ NS := by
    intro w hw
    rw [hNS]
    exact Finset.subset_biUnion_of_mem C hw
  -- `S` is non-empty and has more than `mstar` places
  have hSpos : 0 < S.card := by omega
  obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp hSpos
  have hm : mstar < S.card := by
    have h1 := H1 w₁
    have h2 : (C w₁ ∩ T₀).card ≤ NS.card :=
      Finset.card_le_card (Finset.inter_subset_left.trans (hCsub w₁ hw₁))
    omega
  -- no place of `S` has a candidate in `W`
  have hSsub : ∀ W₀, W₀ ⊆ W →
      S.card ≤ (univ.filter (fun w => Disjoint (C w) W₀)).card := by
    intro W₀ hW₀
    apply Finset.card_le_card
    intro w hw
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.disjoint_left]
    intro y hy hy'
    have hyW : y ∈ W := hW₀ hy'
    rw [hW, Finset.mem_compl] at hyW
    exact hyW (hCsub w hw hy)
  -- `W` is non-empty; one of its vertices shows that `S` is not too large
  have hWpos : 0 < W.card := by omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hWpos
  have hWd : dstar + S.card ≤ Fintype.card R := by
    have h2 := H2 y
    have hsub : univ.filter (fun w => y ∈ C w) ⊆ Sᶜ := by
      intro w hw
      rw [Finset.mem_compl]
      intro hwS
      have hyC : y ∈ C w := (Finset.mem_filter.mp hw).2
      rw [hW, Finset.mem_compl] at hy
      exact hy (hCsub w hwS hyC)
    have h3 := Finset.card_le_card hsub
    rw [Finset.card_compl] at h3
    omega
  -- most of `W` lies in `T₀`
  have hWT : W.card ≤ (W ∩ T₀).card + w0 := by
    have hsub : W ⊆ (W ∩ T₀) ∪ T₀ᶜ := by
      intro z hz
      by_cases hzT : z ∈ T₀
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, hzT⟩)
      · exact Finset.mem_union_right _ (Finset.mem_compl.mpr hzT)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (W ∩ T₀) T₀ᶜ
    omega
  by_cases hcase : Fintype.card R ≤ 3 * (W ∩ T₀).card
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

/-- **Hall's condition from second moments** (Step 6 of `LOG_IMPROVEMENT.md`). The sets `C w`
are the candidates of the places `w : R`. The numbers `π w y` play the role of the probabilities
`P(y ∈ C w)`; only `p₀ ≤ π w y ≤ 1` is used. Suppose that every place has at least `κ·M`
candidates, that every vertex is a candidate of at least `κ·M` places (`M` is the number of
places), and that the centred indicators `ξ w y = 1[y ∈ C w] − π w y` satisfy
`∑_{y ≠ y'} |∑_w ξ w y · ξ w y'| ≤ ε·M³`. If `κ + ε·M < κ³·M·p₀²`, there is an injection that
maps every place to one of its candidates. -/
theorem exists_matching_of_second_moment {R T : Type*} [Fintype R] [Fintype T]
    [DecidableEq R] [DecidableEq T] (C : R → Finset T) (π : R → T → ℝ)
    (κ ε p₀ : ℝ) (hcard : Fintype.card R = Fintype.card T)
    (hκ : 0 < κ) (hε : 0 ≤ ε) (hp₀ : 0 < p₀)
    (hπ : ∀ w y, p₀ ≤ π w y ∧ π w y ≤ 1)
    (ha : ∀ w, κ * Fintype.card R ≤ (C w).card)
    (hb : ∀ y, κ * Fintype.card R ≤ ((univ : Finset R).filter (fun w => y ∈ C w)).card)
    (hc : ∑ y, ∑ y' ∈ (univ : Finset T).erase y,
        |∑ w, ((if y ∈ C w then (1 : ℝ) else 0) - π w y) *
          ((if y' ∈ C w then (1 : ℝ) else 0) - π w y')| ≤ ε * (Fintype.card R : ℝ) ^ 3)
    (hnum : κ + ε * Fintype.card R < κ ^ 3 * Fintype.card R * p₀ ^ 2) :
    ∃ g : R → T, Function.Injective g ∧ ∀ w, g w ∈ C w := by
  rw [← Finset.all_card_le_biUnion_card_iff_exists_injective]
  intro S
  by_contra hlt
  rw [not_le] at hlt
  -- notation
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (Fintype.card R : ℝ) := ⟨_, rfl⟩
  rw [← hM] at ha hb hc hnum
  obtain ⟨ξ, hξ⟩ : ∃ ξ : R → T → ℝ,
      ∀ w y, ξ w y = (if y ∈ C w then (1 : ℝ) else 0) - π w y := ⟨_, fun _ _ => rfl⟩
  have hc' : ∑ y, ∑ y' ∈ (univ : Finset T).erase y, |∑ w, ξ w y * ξ w y'| ≤ ε * M ^ 3 := by
    simpa only [hξ] using hc
  have hSpos : 0 < S.card := lt_of_le_of_lt (Nat.zero_le _) hlt
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hSpos
  have hMpos : 0 < M := by
    have : 0 < Fintype.card R := Fintype.card_pos_iff.mpr ⟨w₀⟩
    rw [hM]
    exact_mod_cast this
  have hlt' : ((S.biUnion C).card : ℝ) < (S.card : ℝ) := by exact_mod_cast hlt
  -- every place has many candidates, so `S` is large
  have hS1 : κ * M < S.card := by
    have h1 : (C w₀).card ≤ (S.biUnion C).card :=
      Finset.card_le_card (Finset.subset_biUnion_of_mem C hw₀)
    have h2 : ((C w₀).card : ℝ) ≤ ((S.biUnion C).card : ℝ) := by exact_mod_cast h1
    linarith [ha w₀]
  -- the vertices that are candidates of no place of `S`
  obtain ⟨U, hU⟩ : ∃ U : Finset T, U = (S.biUnion C)ᶜ := ⟨_, rfl⟩
  have hUcard : (U.card : ℝ) = M - (S.biUnion C).card := by
    rw [hU, Finset.card_compl]
    have hle : (S.biUnion C).card ≤ Fintype.card T := Finset.card_le_univ _
    rw [Nat.cast_sub hle, ← hcard, hM]
  have hUgt : M - S.card < U.card := by
    rw [hUcard]
    linarith
  have hUmem : ∀ y ∈ U, ∀ w ∈ S, y ∉ C w := by
    intro y hy w hw hyw
    rw [hU, Finset.mem_compl] at hy
    exact hy (Finset.mem_biUnion.mpr ⟨w, hw, hyw⟩)
  have hSM : (S.card : ℝ) ≤ M := by
    have := Finset.card_le_univ S
    rw [hM]
    exact_mod_cast this
  have hUne : U.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < U.card := by linarith
    exact_mod_cast this
  -- every vertex is a candidate of many places, so `S` is not too large
  have hS2 : (S.card : ℝ) ≤ M - κ * M := by
    obtain ⟨y, hy⟩ := hUne
    have hsub : (univ : Finset R).filter (fun w => y ∈ C w) ⊆ Sᶜ := by
      intro w hw
      rw [Finset.mem_compl]
      intro hwS
      exact hUmem y hy w hwS (Finset.mem_filter.mp hw).2
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_compl] at h1
    have hle : S.card ≤ Fintype.card R := Finset.card_le_univ _
    have h2 : (((univ : Finset R).filter (fun w => y ∈ C w)).card : ℝ) ≤
        ((Fintype.card R - S.card : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_sub hle, ← hM] at h2
    linarith [hb y]
  -- a test set of size `⌈κ M⌉` inside `U`
  have hτle : ⌈κ * M⌉₊ ≤ U.card := by
    rw [Nat.ceil_le]
    linarith
  obtain ⟨T₀, hT₀U, hT₀card⟩ := Finset.exists_subset_card_eq hτle
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = (T₀.card : ℝ) := ⟨_, rfl⟩
  have hτge : κ * M ≤ τ := by
    rw [hτ, hT₀card]
    exact Nat.le_ceil _
  have hτ0 : 0 < τ := lt_of_lt_of_le (mul_pos hκ hMpos) hτge
  have hξ1 : ∀ w y, ξ w y * ξ w y ≤ 1 := by
    intro w y
    obtain ⟨h1, h2⟩ := hπ w y
    rw [hξ]
    split_ifs
    · have h3 : 0 ≤ 1 - π w y := by linarith
      have h4 : 1 - π w y ≤ 1 := by linarith
      nlinarith
    · nlinarith
  -- upper bound for the second moment
  have hupper : ∑ w, (∑ y ∈ T₀, ξ w y) ^ 2 ≤ τ * M + ε * M ^ 3 := by
    have hexp : ∑ w, (∑ y ∈ T₀, ξ w y) ^ 2 =
        ∑ y ∈ T₀, ∑ y' ∈ T₀, ∑ w, ξ w y * ξ w y' := by
      have hsq : ∀ w, (∑ y ∈ T₀, ξ w y) ^ 2 = ∑ y ∈ T₀, ∑ y' ∈ T₀, ξ w y * ξ w y' := by
        intro w
        rw [sq, Finset.sum_mul_sum]
      rw [Finset.sum_congr rfl (fun w _ => hsq w), Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Finset.sum_comm]
    rw [hexp]
    have hsplit : ∀ y ∈ T₀, ∑ y' ∈ T₀, ∑ w, ξ w y * ξ w y' =
        (∑ w, ξ w y * ξ w y) + ∑ y' ∈ T₀.erase y, ∑ w, ξ w y * ξ w y' := by
      intro y hy
      rw [← Finset.add_sum_erase T₀ _ hy]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hdiag : ∑ y ∈ T₀, ∑ w, ξ w y * ξ w y ≤ τ * M := by
      calc ∑ y ∈ T₀, ∑ w, ξ w y * ξ w y ≤ ∑ y ∈ T₀, M := by
            refine Finset.sum_le_sum (fun y _ => ?_)
            calc ∑ w, ξ w y * ξ w y ≤ ∑ _w : R, (1 : ℝ) :=
                  Finset.sum_le_sum (fun w _ => hξ1 w y)
              _ = M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hM]
        _ = τ * M := by rw [Finset.sum_const, nsmul_eq_mul, hτ]
    have hoff : ∑ y ∈ T₀, ∑ y' ∈ T₀.erase y, ∑ w, ξ w y * ξ w y' ≤ ε * M ^ 3 := by
      calc ∑ y ∈ T₀, ∑ y' ∈ T₀.erase y, ∑ w, ξ w y * ξ w y'
          ≤ ∑ y ∈ T₀, ∑ y' ∈ T₀.erase y, |∑ w, ξ w y * ξ w y'| :=
            Finset.sum_le_sum (fun y _ => Finset.sum_le_sum (fun y' _ => le_abs_self _))
        _ ≤ ∑ y ∈ T₀, ∑ y' ∈ (univ : Finset T).erase y, |∑ w, ξ w y * ξ w y'| := by
            refine Finset.sum_le_sum (fun y _ => ?_)
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
            exact Finset.erase_subset_erase y (Finset.subset_univ T₀)
        _ ≤ ∑ y, ∑ y' ∈ (univ : Finset T).erase y, |∑ w, ξ w y * ξ w y'| := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T₀) ?_
            intro y _ _
            exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        _ ≤ ε * M ^ 3 := hc'
    linarith
  -- lower bound: every place of `S` contributes at least `(p₀ τ)²`
  have hlower : (S.card : ℝ) * (p₀ * τ) ^ 2 ≤ ∑ w, (∑ y ∈ T₀, ξ w y) ^ 2 := by
    calc (S.card : ℝ) * (p₀ * τ) ^ 2 = ∑ _w ∈ S, (p₀ * τ) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ S, (∑ y ∈ T₀, ξ w y) ^ 2 := by
          refine Finset.sum_le_sum (fun w hw => ?_)
          have hval : ∑ y ∈ T₀, ξ w y = -∑ y ∈ T₀, π w y := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl (fun y hy => ?_)
            have hy' : y ∉ C w := hUmem y (hT₀U hy) w hw
            rw [hξ, if_neg hy', zero_sub]
          rw [hval, neg_sq]
          have hsum : p₀ * τ ≤ ∑ y ∈ T₀, π w y := by
            calc p₀ * τ = ∑ _y ∈ T₀, p₀ := by
                  rw [Finset.sum_const, nsmul_eq_mul, hτ]; ring
              _ ≤ ∑ y ∈ T₀, π w y := Finset.sum_le_sum (fun y _ => (hπ w y).1)
          exact pow_le_pow_left₀ (mul_nonneg hp₀.le hτ0.le) hsum 2
      _ ≤ ∑ w, (∑ y ∈ T₀, ξ w y) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            (fun _ _ _ => sq_nonneg _)
  -- the two bounds contradict the numerical hypothesis
  have hmain : (S.card : ℝ) * (p₀ * τ) ^ 2 ≤ τ * M + ε * M ^ 3 := le_trans hlower hupper
  have h1 : 1 < κ ^ 2 * p₀ ^ 2 * M := by
    have h0 : κ < κ ^ 3 * M * p₀ ^ 2 := by nlinarith [mul_nonneg hε hMpos.le]
    have h' : κ * 1 < κ * (κ ^ 2 * p₀ ^ 2 * M) := by nlinarith
    exact lt_of_mul_lt_mul_left h' hκ.le
  have h2 : 0 ≤ (τ - κ * M) * (κ * p₀ ^ 2 * (τ + κ * M) - 1) := by
    apply mul_nonneg (by linarith)
    have h20 : κ * p₀ ^ 2 * (2 * (κ * M)) ≤ κ * p₀ ^ 2 * (τ + κ * M) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have h3 : 0 < κ * p₀ ^ 2 * τ ^ 2 - τ - ε * M ^ 2 := by
    have h4 : 0 < M * (κ ^ 3 * M * p₀ ^ 2 - κ - ε * M) := mul_pos hMpos (by linarith)
    nlinarith [h2, h4]
  have h5 : κ * M * (p₀ * τ) ^ 2 < (S.card : ℝ) * (p₀ * τ) ^ 2 :=
    mul_lt_mul_of_pos_right hS1 (by positivity)
  have h6 : κ * M * (p₀ * τ) ^ 2 < τ * M + ε * M ^ 3 := lt_of_lt_of_le h5 hmain
  nlinarith [mul_pos hMpos h3, h6]

end Erdos1035Attempt

#print axioms Erdos1035Attempt.exists_matching_of_four_conditions
#print axioms Erdos1035Attempt.exists_matching_of_second_moment
