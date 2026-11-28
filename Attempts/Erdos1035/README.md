# Erdős Problem 1035 — partial results (the problem remains open)

**Status: not solved.** Verified in Lean: minimum degree at least `(1 − n^(−9/10))·2^n` forces a
spanning `Q_n` for all large `n` (Theorem R; `PolynomialBound.lean`, `hypercube_isContained_of_rpow_ge`;
the threshold for `n` is not explicit). This is asymptotic and far from a constant. The Formal Conjectures
statement

```lean
theorem erdos_1035 :
    ∃ c > 0, ∀ n : ℕ, ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
      (∀ v, (G.degree v : ℝ) > (1 - c) * 2 ^ n) →
        (SimpleGraph.hypercube n).IsContained G
```

is neither proved nor refuted here. This folder contains partial results only. They fall into three
groups with different levels of checking: Lean-verified, human-style proofs checked only by AI, and
computations.

## Lean-verified (`Main.lean`, `Cells.lean`, `Hall.lean`, `Switching.lean`, `NegDep.lean`, `KillCounting.lean`, `Decomposition.lean`, `ColoredBijections.lean`, `Sampling.lean`, `Allocation.lean`, `ConstantOverN.lean`, `PolynomialBound.lean`)

Eleven independent files and one generated file (`PolynomialBound.lean`), no `sorry`. `#print axioms` reports `propext`, `Classical.choice`, `Quot.sound`
for every theorem below (`decide +kernel` is used, `native_decide` is not). Namespace
`Erdos1035Attempt`.

`Main.lean`:

| Theorem | Statement |
|---|---|
| `exists_packing` | Sauer–Spencer: two graphs on `N` vertices with maximum degrees `d₁`, `d₂` and `2·d₁·d₂ < N` can be packed |
| `erdos_1035_inv_dim` | the statement of the problem with `c` replaced by `1 / (2n)` |
| `erdos_1035_bounded` | for every `n₀` some `c > 0` works for all `n ≤ n₀` |
| `erdos_1035_iff_eventually` | the statement ⟺ its "for all `n ≥ n₀`" form (the left side is checked by `rfl` against the type of `Erdos1035.erdos_1035`) |
| `erdos_1035_const_le` | a constant that works for all `n` satisfies `c ≤ 3/8` (`K₈ − (C₃ ⊔ C₅)` has no `Q₃`) |
| `erdos_1035_eventual_const_le` | a constant that works for all large `n` satisfies `c ≤ 1/2` |
| `threshold_three` | for `n = 3` the exact minimum-degree threshold is `6` |
| `hypercube_isContained_of_labelling` | if the labelling property `LabellingProperty δ m` holds, every graph on `2^(m+1)` vertices with minimum degree `> (1 − δ/2)·2^(m+1)` contains `Q_{m+1}` |
| `erdos_1035_of_labelling` | reduction: the statement of the problem (verbatim) follows from `LabellingProperty δ m` for one `δ > 0` and all large `m`. The labelling property is **not** proved |
| `labellingProperty_of_small` | `LabellingProperty δ m` holds when `4·(m+1)·δ < 1`. This is the range of Sauer–Spencer; it does not give a fixed `δ` for all large `m` |

`Cells.lean`:

| Theorem | Statement |
|---|---|
| `exists_packing_colored` | Sauer–Spencer restricted to bijections that respect colourings of the two vertex sets; only degrees towards the colour class of the moved vertex are bounded |
| `hypercube_isContained_of_cells` | colour `V(G)` by the vertices of `Q_b`, every class of size `2^t`; if each vertex has at most `d` non-neighbours in each class whose colour differs from its own in at most one coordinate, and `2(b+t)d < 2^t`, then `Q_{b+t} ⊆ G`. Classes whose colours differ in two or more coordinates are unrestricted |

`Hall.lean`:

| Theorem | Statement |
|---|---|
| `exists_matching_of_four_conditions` | Lemma H of `POLYNOMIAL_BOUND.md`: four conditions on a bipartite graph (every place has many candidates, every vertex has many places, and two conditions on sets without candidates) give a perfect matching. This is the deterministic last step of Theorem R; the whole theorem is in `PolynomialBound.lean` |
| `exists_matching_of_second_moment` | Step 6 of `LOG_IMPROVEMENT.md`: if every place has at least `κ·M` candidates, every vertex is a candidate of at least `κ·M` places, the centred indicators `ξ w y = 1[y ∈ C w] − π w y` (with `p₀ ≤ π w y ≤ 1`) satisfy `∑_{y≠y′} abs(∑_w ξ w y·ξ w y′) ≤ ε·M³`, and `κ + ε·M < κ³·M·p₀²`, then there is a perfect matching. This is the deterministic last step of Theorem L; the probabilistic part of Theorem L is not formalized |

`Switching.lean`:

| Theorem | Statement |
|---|---|
| `card_matchings_through_edge_mul_le` | counting core of Lemma S of `POLYNOMIAL_BOUND.md`: in a bipartite graph with minimum degree `d` on both sides (`U` and `X` have the same size `u`), the number of perfect matchings through a fixed edge, times `2d − u − 1`, is at most the number of perfect matchings that avoid the edge |
| `card_matchings_insert_mul_le` | Lemma S with fixed pairs: among the perfect matchings that contain a set `M` of pairs, those that contain one more pair have proportion at most `1/(2d − u − k)`, where `k` is the size of `M` |
| `card_matchings_preimage_mul_le` | the chain rule: the perfect matchings that map a vertex of `Q` to every element of a set `J` of `j` vertices have proportion at most `(q/(2d − u − j))^j`, where `q` is the size of `Q` |
| `card_matchings_many_in_image_le` | the pool bound of Claim 3: if the minimum degree is at least `3u/4`, `B` has at most `β·u` vertices and `8.2·β·q ≤ z ≤ u/50`, then at least `z` vertices of `B` lie in `σ(Q)` for at most the proportion `2^(−⌊z/2⌋)` of the perfect matchings `σ` |
| `matchings_nonempty`, `exists_matching_avoiding_pools` | a perfect matching exists (Hall); and if the bounds `2^(−⌊z/2⌋)` of a finite family of pairs `(Q, B)` add up to less than 1, some perfect matching puts fewer than `z` vertices of `B` into `σ(Q)` for every pair of the family |

`NegDep.lean`:

| Theorem | Statement |
|---|---|
| `negative_dependency_prod` | induction step of Lemma N of `POLYNOMIAL_BOUND.md`, in counting form: if `A₁` is negatively dependent on every subfamily of the events `B₁ j` in a finite uniform space `Ω₁`, and likewise `A₂` in `Ω₂`, then `A₁ × A₂` is negatively dependent on the product events `B₁ j × B₂ j` in `Ω₁ × Ω₂` |

`KillCounting.lean` (Lemma K and Lemma K′ of `KILL_COUNTING.md`):

| Theorem | Statement |
|---|---|
| `card_few_survivors_le` | Lemma K′, counting form. A tuple `w : Fin n → Ω` is uniform on a finite set `S` of tuples and chooses the sets `P i (w i)`. Three conditions are assumed in every fibre of every coordinate (a fibre holds the values of one coordinate when the others are fixed): each element of `T` lies in the chosen set for at most the proportion `μ` of the values; the chosen set has at most `β` elements in `T`; and for every `C ⊆ T` with at least `(N/2)·e^(−1.39t)` elements, the chosen set contains more than the proportion `η₂` of `C` for at most the proportion `κ` of the values. If `T` has at least `N/2 + r·β` elements, then for at most the proportion `(nκ)^(r+1) + (r+1)·n^r·(eμn/t)^t` of the tuples fewer than `(N/2)·e^(−1.39t)` elements of `T` lie outside all chosen sets |
| `card_few_survivors_le_of_param` | the same with the parameters of `KILL_COUNTING.md`: `T` has at least `(1 − aη₀)·N` elements, chosen sets of size at most `η₀·N`, `(a + r)·η₀ ≤ 1/2` |
| `card_few_survivors_le_of_independent` | Lemma K: the case of independent choices (`S` is the set of all tuples) |
| `card_forall_notMem_ge` | if in every fibre of every coordinate an element `y` lies in the chosen set for at most the proportion `μ` of the values, then `y` lies outside all chosen sets for at least the proportion `(1 − μ)^n` of the tuples (estimate (E4) of `POLYNOMIAL_BOUND.md`) |
| `sum_mul_le_of_fiber_le` | a bound on the mean in every fibre of a coordinate gives a bound on the mean in `S` (this replaces conditional expectations) |
| `card_tail_le` | the tail event: the proportions removed along a chain add up to more than `t` for at most the proportion `(eμn/t)^t` of the tuples |
| `exists_heavyC_of_tail`, `exists_heavy_family` | Step 1 (deterministic): outside the tail events, a small final set gives `r + 1` heavy steps |
| `card_forall_heavyAt_le` | Claim Q: `k` given steps are all heavy for at most the proportion `k!·κ^k` of the tuples |

`KILL_COUNTING.md` states Lemma K′ for an arbitrary joint distribution with finitely many values. The Lean
version covers the uniform distribution on a set of tuples. That is the form in which Theorem R uses the
lemma (values of random bijections at `n` places); the application is in `R/Places.lean`.

`Decomposition.lean` (Lemma M of `DECOMPOSITION.md`):

| Theorem | Statement |
|---|---|
| `exists_marked_partition` | Lemma M. Let `H` be a set of pairs in `X × Y` in which every `y` has at most `δ·M` neighbours (`M` is the size of `X`), and let `0 < η₂ ≤ 1/4`, `0 < φ ≤ 1/2`, `κ·M ≥ 1`. Then `Y` has a partition, with a set `Ex(T)` of vertices of `X` for every part `T`, such that: (a) for every `C ⊆ T` with at least the proportion `φ` of `T`, fewer than `κ·M` vertices outside `Ex(T)` have more than the proportion `η₂` of `C` as neighbours; (b) every vertex outside `Ex(T)` has fewer than the proportion `η₂/8` of `T` as neighbours, and `Ex(T)` has at most `(10δ/η₂)·M + ν` elements, `ν = 2δ/(η₂κ)`; (c) for every `x`, the parts `T` with `x ∈ Ex(T)` have total size at most `10/η₂` times the degree of `x`; (d) for every `D ≥ 0`, at most `(1 + ν)·2^(−D)` of all vertices of `Y` lie in parts whose size is at most `2^(−νL − (ν+1)D)` times the size of `Y`, `L = log₂(2/(η₂φ))` |
| `exists_marked_partition_aux` | the recursive form: every set `T` with inherited marks has a marked partition (induction on the size of `T`) |
| `exists_dense_subgraph` | a bipartite graph with at least `e > 0` edges between `A` and `B` has a non-empty subgraph in which the vertices on the two sides have degree at least `e/(2a)` and `e/(2b)`, where `a` and `b` are the sizes of `A` and `B` |

The Lean proof of Lemma M is an induction on the size of the part that is split. It does not use the energy
argument of `DECOMPOSITION.md`. In (d) it gives the factor `1 + ν`, which is smaller than the factor
`1 + 64δ/(κη₂³)` of the document.

`ColoredBijections.lean` (the local lemma of Step 6 and the concentration inequality of Step 5 of `POLYNOMIAL_BOUND.md`):

| Theorem | Statement |
|---|---|
| `card_avoid_ge_of_lopsided`, `exists_avoid_of_lopsided` | the lopsided local lemma with weights, for the uniform distribution on a finite set `S`: if every event `E i` is negatively dependent on the events outside its neighbourhood `Γ i` and has proportion at most `x i · ∏ (1 − x j)` (product over `j ∈ Γ i`), then at least the proportion `∏ (1 − x i)` of `S` avoids all events |
| `card_canon_mul_le`, `card_avoid_inter_canon_mul_le` | negative dependency for bijections `U ≃ V` that respect colourings of `U` and `V`: the canonical event of a matching `M` (the bijections that contain all pairs of `M`) is negatively dependent on every family of canonical events that do not conflict with `M`. For one colour class this is Theorem 1 of Lu and Székely; the proof exchanges two values of a bijection |
| `exists_coloredBij_avoiding` | the two results together: if every canonical event of a family has a weight as in the local lemma, the neighbours being the conflicting events, then some colour-respecting bijection avoids all events of the family |
| `card_canon_pairsOn_eq`, `card_filter_evalAt_mul`, `update_mem_validTuples_iff` | the values of a colour-respecting bijection at `n` given places are uniform on the valid tuples (injective, with the right colours); a coordinate of a valid tuple can take exactly the values of its colour that the other coordinates do not use. This is what is needed to apply Lemma K′ (`KillCounting.lean`) to the values at the places of a closed neighbourhood |
| `exists_coloredBij_avoiding_families`, `exists_coloredBij_avoiding_events` | the local lemma in the form used in Step 6: the bad event `Bad i` depends only on the values at the places of a set `D i` and has a factor `lam i`; if for every `σ₀` in the event the factors times the probabilities of the events "`Bad j` holds and its values conflict with the values of `σ₀` on `D i`" add up to at most `τ i`, where `lam i·(1 − τ i) ≥ 1` or `lam i·exp(−2τ i) ≥ 1`, and `lam i` times the probability of agreeing with `σ₀` on `D i` is at most `1/2`, then some colour-respecting bijection avoids all bad events |
| `exists_finset_card_inter_lt` | if every set of a finite family has at most the proportion `α` of a finite type and the number of the sets times `exp(−2t²/w₁)` is less than 1, then some set of `w₁` elements meets every set of the family in fewer than `α·w₁ + t` elements (used for Claim 7) |
| `card_ge_le_of_swap_lipschitz`, `card_le_le_of_swap_lipschitz` | concentration (the inequality of Azuma type for `f` in Step 5): if `F` depends only on the values of the bijection at the places of a set `D`, and exchanging two values of the same colour changes `F` by at most `c`, then `F` deviates from its mean by `t` in one direction for at most the proportion `exp(−2t²/(d·c²))` of the colour-respecting bijections, where `d` is the size of `D` (the document uses the weaker bound `exp(−t²/(2d·c²))`) |

In `POLYNOMIAL_BOUND.md` the random object is one bijection per cell, and Lemma N passes from one cell to
several cells by induction (`NegDep.lean`). In `ColoredBijections.lean` the bijections of all cells form one
bijection that respects the colouring by cells, so that induction is not needed. The applications (the
bounds for the bad events in Step 5 and the choice of the weights in Step 6) are in `R/BadEvents.lean`
and `R/LocalLemma.lean`.

`Sampling.lean` (the sampling argument of Claim 4 of `POLYNOMIAL_BOUND.md`):

| Theorem | Statement |
|---|---|
| `sum_exp_hits`, `card_hits_ge_le`, `card_hits_le_le` | for a tuple that is uniform on the tuples of length `a₀` with entries in a set `𝒜`: the moment generating function of the number of entries in a set `B`, and the two Chernoff bounds that follow from it |
| `exists_sample_tuple` | if the number of vertices of `T` times `exp(−η·a₀/24)` is less than 1, some tuple with entries in `𝒜` has, for every `y ∈ T`: at least `η·a₀/4` entries adjacent to `y` when `y` is adjacent to at least the proportion `η/2` of `𝒜`, and `y` adjacent to at least the proportion `η/8` of `𝒜` when at least `η·a₀/4` entries are adjacent to `y` |
| `exists_sample_dense` | the deduction of Claim 4: if every vertex of `𝒜` is adjacent to more than the proportion `η` of a set `C ⊆ T`, then for some tuple the set `C₀` of the vertices of `T` with at least `η·a₀/4` adjacent entries has more than `η/2` times as many elements as `C`, and at least the proportion `η/16` of `𝒜` is adjacent to more than the proportion `η/16` of `C₀` |

`Allocation.lean` (Claim 2 of `POLYNOMIAL_BOUND.md`):

| Theorem | Statement |
|---|---|
| `exists_allocation` | Claim 2 in an abstract form: `Y` has `c·s` elements; the big parts `T k` are pairwise disjoint, each has at least `s/β` elements, together they have at least half of `Y`, and at most the proportion `σ` of `Y` lies outside them. Then there are sets `T′ k` that partition `Y` and numbers `cnt k` with sum `c` such that `T′ k` has `cnt k · s` elements, at most the proportion `β` of `T k` lies outside `T′ k`, and the elements of `T′ k` outside `T k` number at most `2σ + 2β` times the size of `T k` (the document has `2σ + 3β`) |
| `exists_partition_card`, `exists_disjoint_subsets_card` | a type with `∑ cnt k` elements has a partition into sets with `cnt k` elements (the sets of cells of the parts); demands that add up to the size of a set can be met by pairwise disjoint subsets |

`PolynomialBound.lean` (generated; the tools above and the assembly of Theorem R in one file):

The folder is not a Lake library, so its files cannot import each other, and the assembly of Theorem R
needs most of the tool files. The script `scripts/build_polynomial_bound.py` concatenates the reduction to
the labelling property, the tool files (`Hall`, `Switching`, `KillCounting`, `Decomposition`,
`ColoredBijections`, `Sampling`, `Allocation`) and the parts of the assembly in `R/` into
`PolynomialBound.lean`. That file is not edited by hand. The parts in `R/` that begin with
`import E1035.…` are not checked on their own; they are checked as parts of `PolynomialBound.lean`.

To compile one part on its own during development, first compile the files that it imports to `.olean`
files, in dependency order, with `lake env lean -o <dir>/E1035/<Name>.olean <file>`, where `LEAN_PATH` is
the value of `lake env printenv LEAN_PATH` followed by `<dir>`. Then run `lake env lean` on the part with
the same `LEAN_PATH`. These `.olean` files are not part of this folder, and the check of
`PolynomialBound.lean` does not use them.

**The assembly is complete: the last two theorems of the file, `hypercube_isContained_of_rpow`
(minimum degree above the bound) and `hypercube_isContained_of_rpow_ge` (minimum degree at least the
bound), are Theorem R.** It is weaker than the statement of the problem, which asks for a constant. The
parts:

| Part | Theorem | Statement |
|---|---|---|
| `R/Cube.lean` | `card_cellSet`, `exists_nbhdTuple_eq_iff`, `card_cellOf_nbhdTuple_ne_le`, `card_nearCells_le` | cells of the cube (the first `b` coordinates of a place) and closed neighbourhoods: a cell has `2^(m−b)` places; the closed neighbourhood of a place is the set of the places that differ from it in at most one coordinate; the cells of a closed neighbourhood are near the cell of its centre |
| `R/Regions.lean` | `exists_regions` | Steps 1 and 2: the big parts of the decomposition of Lemma M with their exceptional sets, properties (M1)–(M3), and the allocation of cells to the big parts (Claim 2) |
| `R/Pools.lean` | `exists_pools` | Step 3 (Claims 3 and 4), under explicit numerical conditions: a bijection `F` from the places to the vertices of `X` whose pools `F(Cell q)` avoid the exceptional sets of the nearby parts, such that every `D(y)` meets every pool in fewer than `z₁` vertices and, for every big part `T`, every cell near `T` and every large `C ⊆ T`, fewer than `κ·s` vertices of the pool are adjacent to more than the proportion `η₂` of `C` |
| `R/Places.lean` | `card_coloredBij_few_free_le`, `card_labellings_few_free_le`, `card_labellings_few_free_le_of_apply_eq`, `card_labellings_forall_notMem_ge` | Step 4 (Claim 5): Lemma K′ for the labels that a uniformly random labelling gives to the closed neighbourhood of a place; the estimates (E1)–(E4) for one place, also among the labellings that give a fixed label to one place of the neighbourhood |
| `R/BadEvents.lean` | `card_labellings_countPlaces_ge_le`, `card_labellings_countPlaces_le_le`, `card_labellings_badPart_le` | Step 5 (Claim 6): a count of the places of a region with a property of the labels of their closed neighbourhoods is concentrated around its mean; so the bad event of a part (the events G², G³ and G⁴) is rare, given the estimates of Claim 5 |
| `R/LocalLemma.lean` | `exists_labelling_avoiding` | Step 6: a labelling that avoids the bad events of all places and of all parts, given the bounds for their probabilities and two numerical conditions on the weights |
| `R/Matching.lean` | `card_le_card_biUnion_of_four_conditions`, `exists_injective_of_regions`, `exists_subset_card_inter_lt`, `exists_injective_free` | Step 7: Lemma H for a set of places and a set of vertices, as Hall's condition; the union of the regions; a subset of given size that meets given sets in about the expected proportion (Claim 7 in general form); and the conclusion: if a labelling of `X` avoids the bad events of all places and all parts, and large sets contain regular subsets, then there is an injection `g` from the places to `Y` such that `g w` is free at every place `w` |
| `R/Combine.lean` | `exists_free_labelling` | Steps 4–7 joined: from the properties of the parts and the pools (Steps 1–3) and a list of numerical conditions, a labelling `σ` of `X` and an injective labelling `g` of `Y` such that no pair of `H` gets labels at Hamming distance at most `1` |
| `R/Assembly.lean` | `labellingProperty_of_numCond` | Steps 1–7 joined: the structure `NumCond` lists the numerical conditions of the proof in dimension `m`; under these conditions the labelling property `LabellingProperty δ m` holds |
| `R/Numerics.lean`, `R/NumericsPart.lean`, `R/NumericsFields.lean` | `partBound_le`, `hpart_of`, `exists_numCond_of_master` | the numerical conditions: the structure `Master` lists fifteen inequalities between `n = m + 1`, `x = n^(1/10)`, `t = 18·e^16·x`, the number `r` of heavy steps and the numbers `b`, `b₂` of coordinates; from them the remaining parameters are chosen and `NumCond` is proved |
| `R/Final.lean` | `exists_master`, `exists_labellingProperty_rpow`, `hypercube_isContained_of_rpow`, `hypercube_isContained_of_rpow_ge` | `Master` holds when `log x ≥ 20·e^16` and `x ≥ 2·10^11·e^16`; so `LabellingProperty (2·(m+1)^(−9/10)) m` holds for every large `m`; and **Theorem R**: there is `n₀` such that every graph on `2^n` vertices with `n ≥ n₀` and minimum degree `> (1 − n^(−9/10))·2^n` contains `Q_n`; the same with minimum degree `≥ (1 − n^(−9/10))·2^n` (the number of pairs at a vertex is an integer, so the labelling property passes to a slightly larger density) |

Differences between the Lean proof and `POLYNOMIAL_BOUND.md`:

- Both forms of the hypothesis are proved: minimum degree above `(1 − n^(−9/10))·2^n` (strict inequality,
  as in the statement of the problem) and minimum degree at least this bound (as in the document).
- The parameters are simpler than in the document (they are functions of `x = n^(1/10)`; see `NOTES.md`,
  追記35), and the constants differ, for example `K = e^16` instead of `e^15`.
- The threshold `n₀` is not explicit. The Lean proof needs `log x ≥ 20·e^16`, that is `n` above about
  `exp(1.8·10^9)`. This is far larger than the `10^351` of the document. No attempt was made to reduce
  it.
- The random object is one bijection that respects the colouring by cells, and a place is never
  conditioned on the labels outside its closed neighbourhood.

The Lean kernel checked the proof. No human has read the Lean statements of the intermediate lemmas.
The final statement is short and can be compared with the statement of the problem by eye.

`ConstantOverN.lean` (a spanning hypercube under minimum degree `(1 − ln n/(3840n))·2^n`):

| Theorem | Statement |
|---|---|
| `hypercube_isContained_of_log_div_dim` | the strongest Lean-verified result of this folder before Theorem R was formalized (for large `n` it is weaker than `hypercube_isContained_of_rpow`): there is `n₀` such that every graph on `2^n` vertices with `n ≥ n₀` and minimum degree `> (1 − ln n/(3840n))·2^n` contains `Q_n`. Sauer–Spencer gives `1/(2n)` in place of `ln n/(3840n)`. This is **not** the statement of the problem, which asks for a constant |
| `hypercube_isContained_of_const_div_dim` | for every constant `C` there is `n₀` such that every graph on `2^n` vertices with `n ≥ n₀` and minimum degree `> (1 − C/n)·2^n` contains `Q_n` (a consequence of the row above for large `n`; proved separately) |
| `exists_labelling_of_log`, `exists_labelling_of_large` | the bipartite forms: `LabellingProperty (ln m/(960m)) m` holds for all large `m`, and so does `LabellingProperty (L/m) m` for every `L > 0` |
| `card_ge_le_of_bounded_differences`, `card_le_le_of_bounded_differences` | McDiarmid's bounded differences inequality for the uniform measure on a finite product space `ι → α`: the numbers of points with `F ≥ avg F + t` and with `F ≤ avg F − t` are at most `card (ι → α)·exp (−2t² / ∑ c i²)` |
| `card_avoid_ge_of_local_lemma` | the symmetric Lovász local lemma with its lower bound: if every event is determined by a set of coordinates, meets the coordinates of at most `D` other events and has proportion at most `x·(1 − x)^D`, the proportion of the points avoiding all events is at least `(1 − x)^(number of events)` |
| `card_avoid_nbhd` | placement by independent translations of blocks (cosets of a code of minimum distance 3): the labels of a closed neighbourhood of the cube are independent |
| `exists_regular_labelling` | a regular base labelling exists (counting over all bijections) |
| `card_all_many_cand_ge`, `card_few_places_le`, `avg_secondMoment_le`, `card_large_secondMoment_le` | the three good events: every place has many candidates (local lemma), every vertex has many places, and the second moment is small |
| `exists_labelling_of_numeric`, `exists_labelling_of_conditions` | assembly under explicit numerical conditions, and the choice of the parameters |

The proof follows the plan of Theorem L (`LOG_IMPROVEMENT.md`), rearranged for formalization (the blocks
are cosets of a code of minimum distance 3, and the placement is a base labelling composed with
independent translations of the blocks). So Theorem L is verified in Lean with the constant `1/3840` in
place of `1/80`. The file is self-contained: it repeats the reduction of `Main.lean` and the second-moment
Hall lemma of `Hall.lean`, because the files of this folder cannot import each other. `n₀` is not
explicit. McDiarmid's inequality and the local lemma are proved in the file (they are not in Mathlib).
Theorem R is formalized as a whole in `PolynomialBound.lean` (see above). Its general tools are in
`Hall.lean`, `Switching.lean`, `KillCounting.lean`, `Decomposition.lean`, `ColoredBijections.lean`,
`Sampling.lean` and `Allocation.lean`; `NegDep.lean` is not used. Their application to the setting of
Theorem R (the choice of the parameters, the bad events, the weights of the local lemma and the
numerical conditions) is in the parts of `R/`.

Check (inside a `formal-conjectures` checkout, Lean `v4.33.1`, with the module
`FormalConjectures.ErdosProblems.«1035»` built):

```
lake env lean Attempts/Erdos1035/Main.lean
lake env lean Attempts/Erdos1035/Cells.lean
lake env lean Attempts/Erdos1035/Hall.lean
lake env lean Attempts/Erdos1035/Switching.lean
lake env lean Attempts/Erdos1035/NegDep.lean
lake env lean Attempts/Erdos1035/KillCounting.lean
lake env lean Attempts/Erdos1035/Decomposition.lean
lake env lean Attempts/Erdos1035/ColoredBijections.lean
lake env lean Attempts/Erdos1035/Sampling.lean
lake env lean Attempts/Erdos1035/Allocation.lean
lake env lean Attempts/Erdos1035/ConstantOverN.lean
lake env lean Attempts/Erdos1035/PolynomialBound.lean
```

Expected output: ten, two, two, seven, one, nine, three, 14, five, three, 31 and 20 lines `… depends on axioms: [propext, Classical.choice, Quot.sound]`,
no errors, no warnings. The last check takes about 6 minutes; its last two lines are the lines for
`Erdos1035Attempt.hypercube_isContained_of_rpow` and `Erdos1035Attempt.hypercube_isContained_of_rpow_ge`.

`LabellingProperty δ m` says: for every set `H` of pairs in `Fin (2^m) × Fin (2^m)` in which each element
of either side lies in at most `δ·2^m` pairs, there are injections `f g : (Fin m → Bool) → Fin (2^m)` such
that `(f a, g a′) ∉ H` whenever `a` and `a′` differ in at most one coordinate. So, in Lean, the problem is
reduced to proving `LabellingProperty δ m` for one `δ > 0` and all large `m`. Theorem R proves it only
for `δ = 2·(m+1)^(−9/10)`, which tends to `0` (`exists_labellingProperty_rpow`).

## Human-style proofs, not formalized

These were written by an AI. Where noted, a second AI agent refereed them. No human has checked them.
Theorem R is now verified in Lean (`PolynomialBound.lean`) with other parameters and a larger,
non-explicit `n₀`. The text of `POLYNOMIAL_BOUND.md` itself, with its parameters and its `n₀` of about
`10^351`, is not formalized line by line.

| File | Result | Checking |
|---|---|---|
| `LOG_IMPROVEMENT.md` | minimum degree `≥ (1 − ln n/(80n))·2^n` forces a spanning `Q_n` for large `n` (Sauer–Spencer gives `1/(2n)`) | refereed by an AI agent; valid for `n ≥ 154 055`; beats Sauer–Spencer only for `n > e^40`. A version with the constant `1/3840` and an unspecified `n₀` is verified in Lean (`ConstantOverN.lean`, `hypercube_isContained_of_log_div_dim`); the text of this document itself, with the constant `1/80`, is not formalized |
| `PSEUDORANDOM_CASE.md`, Theorem P | constant `c ≤ 1/100`, for complements without sets that are `2c`-covered by many vertices | refereed by an AI agent |
| `PSEUDORANDOM_CASE.md`, Theorem P′ | constant `c ≤ 2·10⁻⁴`, for complements without large 80%-dense spots | refereed by an AI agent (one numerical slip found and fixed) |
| `PSEUDORANDOM_CASE.md`, Theorem S | constant `c ≤ 1/100`, under one inequality on the codegrees of one side (a second-moment condition) | refereed by an AI agent (proof found correct; a wrong example was replaced) |
| `MIXED_CASE.md`, Theorem T | cells are given: density `c ≤ 1/100` between near cells under a codegree condition, no restriction between far cells | refereed by an AI agent (theorem and proof found correct; two remarks corrected) |
| `STRUCTURED_CASE.md`, Theorem C | constant density allowed when the complement's edges mostly join cells that are far apart | refereed by an AI agent; the same argument is Lean-verified in `Cells.lean` for the non-bipartite form |
| `STRUCTURED_CASE.md`, Lemma D | a decomposition of one side by an energy argument | refereed by an AI agent |
| `STRUCTURED_CASE.md`, Lemma D* | the decomposition in the form needed by Lemma K, and the corollary that combines them | not refereed; superseded by Lemma M and Lemma K′ |
| `KILL_COUNTING.md`, Lemma K | a bad position needs `r + 1` separate rare events: probability at most `(nκ)^(r+1)` plus a tail term | refereed by an AI agent; Lean-verified in `KillCounting.lean` |
| `KILL_COUNTING.md`, Lemma K′ | Lemma K with independence replaced by conditional bounds (needed for random bijections) | refereed by an AI agent; Lean-verified in `KillCounting.lean` for the uniform distribution on a set of tuples |
| `DECOMPOSITION.md`, Lemma M | decomposition of one side with marks: few vertices cover a large part of any big subset of a part, each vertex is split off a bounded number of times, tiny parts are rare | refereed by an AI agent (about 177 000 simulated steps of the procedure, no failed assertion); Lean-verified in `Decomposition.lean` |
| `POLYNOMIAL_BOUND.md`, Theorem R | minimum degree `≥ (1 − n^(−9/10))·2^n` forces a spanning `Q_n` for `n ≥ n₀` (the proof needs `n₀` of about `10^351`) | checked by three AI agents (ingredients; assembly; an independent audit with an exact numerical attack on Lemma K, about 3.5 million cases, no violation); seven slips repaired, no gap found. The theorem is Lean-verified with other parameters and a non-explicit `n₀` (`PolynomialBound.lean`, `hypercube_isContained_of_rpow_ge`) |

Theorem R joins the pseudo-random case and the structured case when the complement has maximum degree
at most `n^(−9/10)·2^n`. For a constant `c` the joining statement is missing, and the method of Theorem R
does not give it. `NOTES.md` records what was tried and why it is not enough.

## Computed, not formalized (`scripts/`)

Write `τ_n` for the least `d` such that every graph on `2^n` vertices with minimum degree `≥ d`
contains a spanning `Q_n`.

- `10 ≤ τ₄ ≤ 13`.
  Lower bound: two disjoint `K₆` plus four vertices adjacent to everything (minimum degree 9) has no
  `Q₄`, because every 6-set `A ⊂ V(Q₄)` has `|A ∪ N(A)| ≥ 13`. Checked both over all 6-subsets
  (`verify_small.py`) and by a direct embedding search with a positive control (`check_tau4_lower.py`).
  Upper bound: the 51 edge-maximal graphs with maximum degree `≤ 2` on 16 vertices all pack with `Q₄`
  (`check_tau4_upper.py`).
- Complete bipartite graphs `K_{s,t}` in the complement, with sizes taken from Harper's
  vertex-isoperimetric theorem, give `τ_n ≥ 2^(n−1) + Θ(2^n/√n)` and, for `n ≤ 14`, the bound
  `c ≤ 23/64` (at `n = 7`) on any admissible constant (`harper_table.py`). This is rigorous modulo
  Harper's theorem and is cross-checked exhaustively for `n = 4` and for `n = 5`, sizes 8–10.
- `slices_example.py` (`n = 12`): a complement of degree about `M/4` for which a uniformly random placement
  of the even vertices leaves a maximum matching of only 956–992 out of 2048, while a placement that
  follows the structure gives a perfect matching.
- `greedy_hall.py` (`n = 12`): experiments with random and greedy placements.
- `tree_example.py`: a tree-shaped complement in which every complete bipartite piece is small, but a
  random placement leaves a constant proportion of places without any candidate (simulation of the
  independent model; the frequencies agree with an exact recursion). See `NOTES.md`, section 追記18.
- `tree_placement.py` (`m = 10, 11, 12`): a small tree-shaped instance on which a placement that follows
  the tree is compared with a random placement. The placement that follows the tree **fails**: under its
  rule 8 to 87 vertices of `X` may be put in no cell. The instances are too small to test the asymptotic
  picture, so the experiment is inconclusive. See `NOTES.md`, section 追記22.

## Files

- `Main.lean`, `Cells.lean`, `Hall.lean`, `Switching.lean`, `NegDep.lean`, `KillCounting.lean`,
  `Decomposition.lean`, `ColoredBijections.lean`, `Sampling.lean`, `Allocation.lean`, `ConstantOverN.lean` —
  the independent Lean files
- `R/` — the parts of the assembly of Theorem R (they are checked as parts of `PolynomialBound.lean`)
- `PolynomialBound.lean` — generated by `scripts/build_polynomial_bound.py` from the files above; contains
  Theorem R
- `LOG_IMPROVEMENT.md`, `PSEUDORANDOM_CASE.md`, `STRUCTURED_CASE.md`, `MIXED_CASE.md`, `KILL_COUNTING.md`,
  `DECOMPOSITION.md`, `POLYNOMIAL_BOUND.md` — human-style proofs
- `NOTES.md` — working notes in Japanese: status, literature check, analysis, open points
- `scripts/` — the checks above with their logs

## Provenance

All mathematics, Lean code, scripts and text in this folder were produced by Claude Code (Anthropic) in
one autonomous session (models `claude-opus-5-5`, then `claude-fable-5-2`). The Lean files were compiled
and the scripts were run by the AI on the repository owner's machine. No human has independently
checked the mathematics.
