# Erdős #1182 — notes

**Status (2026-11-28): parts (i), (ii) and (iii) are proved in Lean in `Main.lean`.**

    theorem Erdos1182.erdos_1182_i :
        (fun n : ℕ => (f n : ℝ)) =Θ[Filter.atTop]
          fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log n)

    theorem Erdos1182.erdos_1182_ii :
        (fun n : ℕ => (F n : ℝ)) =Θ[atTop] erdos_1182.parts.ii.answer

    theorem Erdos1182.erdos_1182_iii :
        ¬ Tendsto (fun n : ℕ => (F n : ℝ) / n) atTop atTop

`f`, `F` and `erdos_1182.parts.ii.answer` (`fun n ↦ (n : ℝ)`) are those of
`FormalConjectures/ErdosProblems/1182.lean`. The file has no `sorry`, and `#print axioms` gives
`[propext, Classical.choice, Quot.sound]` for all three theorems (§5).

A walk-through of the proofs for human readers (in Japanese, not machine-checked) is in `PROOF.md`.

Two versions of `Main.lean` exist, as two commits of the branch `erdos-1182-attempt`:

- Commit `66c43b0` has part (i) only (9789 lines, SHA-256 `b680af66…17b0`). This is the version
  that was submitted to erdosproblemaday.com.
- The next commit adds parts (ii) and (iii) (10469 lines, SHA-256 `17abb88c…438f`). This is the
  current version; it has not been submitted anywhere.

What this does and does not mean:

- The statements are checked by the Lean kernel against the Formal Conjectures definitions. That
  those definitions (`f`, `F`, `IsTriangleGood`, `SimpleGraph.graphRamsey`) say what the problem
  means was read by the author of these notes (§1), not by anyone else.
- Part (i). The lower bound is BEFRS80, Theorem 2. The upper bound `f(n) ≪ n^{3/2} √(log n)` is not
  in the refereed literature as far as the searches of §2 found. The proof here was designed and
  written in one session by an AI (Claude) and has not been read by a human. The only evidence of
  its correctness is the kernel check.
- Parts (ii) and (iii) are known results (Formal Conjectures labels them `research solved`). The
  proofs here were written without the original papers: the lower bound is Chvátal's theorem for
  `K_3`, the upper bound uses expanding graphs and the blow-up of the 5-cycle, with the constant
  `513` instead of Brandt's `84`.
- The Formal Conjectures stub `erdos_1182.parts.i` has the form `… =Θ[atTop] answer` with
  `answer := sorry`, so it cannot be closed literally. `Main.lean` checks mechanically
  (`erdos_1182_i_statement_with%`, after `FinalPart`) that `erdos_1182_i` is exactly that statement
  with `answer` replaced by `fun n ↦ (n : ℝ) ^ (3 / 2 : ℝ) * √(log n)`. The statements of parts
  (ii) and (iii) have concrete right-hand sides; `erdos_1182_ii` and `erdos_1182_iii` have exactly
  their types (checked with `statement_of%` in `PartIIPart`).
- Nothing under `FormalConjectures/` was changed.

## 1. The problem in FC terms

- `graphRamsey K3 G = sInf {N | ∀ C : SimpleGraph (Fin N), K3 ⊑ C ∨ G ⊑ Cᶜ}`.
- `IsTriangleGood G` (G on `Fin n`): `graphRamsey K3 G = 2n − 1`.
- `f n = sSup {|E(G)| : G connected on Fin n, IsTriangleGood G}`.
- `F n = sSup {q ≤ C(n,2) : every connected G on Fin n with |E(G)| ≤ q is IsTriangleGood}`.
- `erdos_1182.parts.i`: an explicit `g` with `(fun n ↦ (f n : ℝ)) =Θ[atTop] g`.
  Answer: `g n = n^(3/2) · √(log n)`.
- `erdos_1182.parts.ii`: `(fun n ↦ (F n : ℝ)) =Θ[atTop] (fun n ↦ n)`.
- `erdos_1182.parts.iii`: `F(n)/n` does not tend to infinity.

## 2. Sources

| Statement | Source | How checked |
|---|---|---|
| `R(K3,G) ≥ 2n−1` for connected G (colour `K_{n−1,n−1}` red) | BEFRS80 p.193 | Lean: `ramsey_ge` |
| `A n^{3/2} √log n < f(n) < B n^{5/3} (log n)^{2/3}` | BEFRS80, Theorem 2 (their `g`); scan `renyi.hu/~p_erdos/1980-04.pdf` | read p.199 on 2026-11-27. Lower bound: `G = K_1 + H`, `H = t·K_s ∪` isolated vertices, `s ≈ √(n log n)`, via Ajtai–Komlós–Szemerédi. Lean: `f_lower`, `f_upper_befrs` |
| `r(K_s,G) ≥ c (m/log m)^{(s+1)/(s+3)}`; `s=3` gives `f(n) ≪ n^{3/2} log n` | Sudakov, SIAM J. Discrete Math. 21 (2007) 980–986, Thm 1.1, arXiv:0706.4102 | read (HTML) on 2026-11-27. Lean: `exists_triangleFree_hitting`, `f_upper_sudakov` |
| "We think … `r(K3,G) ≥ c m^{2/3}/log^{1/3} m` for every graph G of size m" | Sudakov 2007, §3 | read; stated as a belief. Lean: `SudakovConjecture` (a definition; the general conjecture is not proved here, only the range needed for `f`) |
| `R(K3,G) ≥ c m^{2/3}/(log m)^{1/3}` and `f(n) = Θ(n^{3/2}√log n)` | "Minimum Ramsey numbers for graphs with a prescribed number of edges", author "Anonymous", Zenodo, DOI 10.5281/zenodo.22697303, v1, 2026-09-10 | read the 10-page PDF and the README of its Lean archive on 2026-11-27. **Unrefereed; by its own declaration AI-generated.** Its Lean archive assumes the Bennett–Bohman estimates for the triangle-free process as a hypothesis. Its code was not compiled (third-party code) and not used. |
| No refereed proof of the upper bound for `f` | web searches on 2026-11-27 | nothing found |
| Status of #1182 on erdosproblemaday.com | its problem page, read on 2026-11-28 | "OPEN" (database updated 2026-03-07); the site's own report of 2026-07-27 gives the same known bounds `n^{3/2}√log n ≪ f(n) ≪ n^{3/2} log n` |
| `R(K_3,T) = 2n−1` for trees (Chvátal 1977); `F(n) ≥ n−1` | docstrings of the FC file ([Ch77], [BEFRS80]) | papers not opened. Lean: `chvatal`, `F_ge_pred` |
| `F(n) ≤ 84n` (Brandt 1996, via expanding graphs); `F(n) < 50n` (Nikiforov–Rousseau 2009) | docstrings of the FC file ([Br96], [BBH98], [NiRo09]) | papers not opened. Lean: only the weaker `F_le : F n ≤ 513 n` for `n ≥ 82` |
| `erdosproblems.com/1182` | — | not read (its robots.txt asks AI agents not to) |

The strategy of the upper bound for `f` is that of the preprint (early triangle-free process,
one-sided control of the open pairs of every copy, union bound over embeddings, degree
splitting); the analysis of the process goes back to Bohman 2009 and Bennett–Bohman 2016. The
difference: here the concentration of the process is proved inside the file, in a finite and
elementary form (§4).

## 3. What `Main.lean` proves (all with axioms `propext`, `Classical.choice`, `Quot.sound`)

| Theorem | Statement |
|---|---|
| `erdos_1182_i` | `(fun n ↦ (f n : ℝ)) =Θ[atTop] (fun n ↦ n^(3/2) * √(log n))` |
| `erdos_1182_ii` | `(fun n ↦ (F n : ℝ)) =Θ[atTop] erdos_1182.parts.ii.answer` — same type as FC `erdos_1182.parts.ii` |
| `erdos_1182_iii` | `¬ Tendsto (fun n ↦ (F n : ℝ) / n) atTop atTop` — same type as FC `erdos_1182.parts.iii` |
| `f_isBigO_upper`, `f_upper_sharp` | the upper bound for `f`, as `=O` and as `∃ B > 0, ∀ᶠ n, f n ≤ B n^(3/2) √(log n)` |
| `f_lower` | `∃ A > 0, ∀ᶠ n, A * n^(3/2) * √(log n) < f n` — same type as FC `erdos_1182.variants.f_lower` (`A = 1/257`, `n ≥ 2^24`) |
| `f_upper_sudakov` | `∃ B > 0, ∀ᶠ n, f n < B * n^(3/2) * log n` (`B = 341`, `n ≥ 2^10`) |
| `f_upper_befrs` | `∃ B > 0, ∀ᶠ n, f n < B * n^(5/3) * (log n)^(2/3)` — same type as FC `erdos_1182.variants.f_upper` |
| `tendsto_log_f_div_log` | `log (f n) / log n → 3/2` |
| `ramsey_ge` | `2n − 1 ≤ graphRamsey K3 G` for connected `G` — same type as FC `erdos_1182.variants.ramsey_ge` |
| `chvatal` | every tree on `Fin n` is `IsTriangleGood` — same type as FC `erdos_1182.variants.chvatal` |
| `F_ge_pred` | `2 ≤ n → n − 1 ≤ F n` — same type as FC `erdos_1182.variants.F_ge_pred` |
| `F_le` | `82 ≤ n → F n ≤ 513 * n` |
| `blockerStatement` | there is a constant `A ≥ 1` (the proof takes `A = 1000`) such that for all large `N`: every graph `H` with `1 ≤ k ≤ N` vertices, `Δ(H) ≤ N^{9/10}` and at least `A · k · √(N log N)` edges has a triangle-free graph on `N` vertices meeting all its copies |
| `ramsey3_lower_kim` | Kim's theorem `R(3,k) > c k²/log k`: `∃ c > 0, ∀ᶠ k, ¬ Ramsey3 ⌈c k²/log k⌉₊ k` (corollary, via `kim_of_f_upper`) |
| `f_isTheta_of_sudakovConjecture` | the conditional form (kept; no longer needed for part (i)) |

The thresholds "for all large `N`" in `blockerStatement` are astronomically large (the proof
uses `log N ≥ 10000`, `N^{1/200} ≥ 10^4` and non-explicit thresholds from `Filter.Eventually`);
the result for `f` is asymptotic only, and the constant `B` of its upper bound is not explicit.
The bounds for `F` are explicit.

## 4. Outline of the proofs

Sections of `Main.lean` in brackets.

### 4.1 The upper bound for `f`

1. **Reduction** [`ReductionPart`]. `f(n) ≪ n^{3/2}√log n` follows from `BlockerStatement`:
   with `N = 2n − 1`, a connected `G` on `n` vertices with many edges has a subgraph `H` with
   `Δ(H) ≤ N^{9/10}` and `e(H) ≥ A v(H) √(N log N)` (degree splitting), and a triangle-free `C`
   on `N` vertices meeting all copies of `H` shows `G ⋢ Cᶜ`.
2. **Process** [`ProcPart`]. Histories `s : List (Sym2 (Fin N))`, state `J = s.toFinset`; `uv` is
   open if `u ≠ v`, `uv ∉ J` and `u`, `v` have no common `J`-neighbour; a step adds a uniformly
   random open pair. `massFrom r F s` is the expectation of `F` after `r` steps, defined by
   recursion with finite sums (no measure theory). **Master lemma** `massFrom_goodAll_ge`:
   if nonnegative potentials `Ψ_c` are supermartingales along good histories and `Ψ_c ≥ Λ_c`
   whenever cause `c` makes a history bad for the first time, then
   `mass(good for I steps) ≥ 1 − Σ_c Ψ_c(∅)/Λ_c`.
3. **Exact one-step identities** [`StepPart`] for `Q = #open pairs`, `X(uv) = #{w : uw, vw open}`,
   `Y(uv) = #{w : one of uw, vw chosen, the other open}`: `ΔQ = −1 − Y(e)`, and the sums over
   the open pairs `e` of `ΔX`, `ΔY`; bounded one-step changes via degrees and codegrees.
4. **Trajectory and errors** [`TrajPart`]. `Q̂, x̂, ŷ` are defined by the same recursion with means
   in place of the counts (no closed forms); the errors by `eQ' = eQ + eY`, `eX' = eX + DX`,
   `eY' = eY + DY` (no self-correction; a Gronwall argument gives `eX ≤ N^{−1/20} x̂`,
   `eY ≤ N^{−1/20}(ŷ + N^{9/20})`, `eQ ≤ N^{−1/20} Q̂`). Horizon `⌊(√γ/3) N^{3/2} √(log N)⌋`,
   `γ = 1/2000`; up to it `Q̂ ≥ C(N,2) N^{−γ}`.
5. **Good histories** [`GlobalPart`]: valid; `|X − x̂| ≤ eX`, `|Y − ŷ| ≤ eY` for all open pairs;
   degrees `≤ N^{51/100}`; codegrees `≤ N^{1/40}`; every edge set `W_c` of the family keeps at
   least `(m/2) g_i` open pairs. Then `|Q − Q̂| ≤ eQ` holds deterministically.
6. **Potentials** [`MartRealPart`, `MartPart`, `CausesPart`, `Causes2Part`, `WCountPart`,
   `CausesWPart`]: exponential potentials for `±(X − x̂)`, `±(Y − ŷ)` per ordered pair;
   `2^deg/ρ^i`, `2^codeg/ρ^i`; a Bennett-type potential for each edge set (second moment of the
   one-step loss via degrees, codegrees and `Δ(H)`).
7. **Union bound** [`AssemblePart`, `BlockerPart`]: `mass(good) ≥ 29/40`; along good histories a
   fixed edge set with `m` pairs is missed with mass `≤ (1 − m/(5C(N,2)))^{horizon}`; the family
   of all embeddings of `H` has at most `N^k` members; so some valid history hits every copy of
   `H`, and its pairs form a triangle-free graph.
8. **Numerics** [`NumDefsPart`, `NumGlobalProofPart`, `NumEdgeProofPart`]: all inequalities
   between the parameters hold for large `N`.

### 4.2 The bounds for `F`

1. **Lower bound** [`TreeEmbedPart`, `PartIIPart`]. A connected graph with at most `n − 1` edges
   is a tree. Let `C` be triangle-free on `2n − 1` vertices. If some vertex has `C`-degree at
   least `n`, its neighbourhood is an independent set of `C`, a `K_n` in the complement.
   Otherwise every vertex `w` has a neighbour in the complement outside any set `S ∋ w` with
   fewer than `n` elements, and a tree embeds greedily by leaf removal
   (`exists_embedding_of_connected_of_card_edges`). Hence `n − 1 ≤ F n`.
2. **Sparse expanding graphs** [`ExpanderPart`]. For `n ≥ 1` there is a graph with at most
   `512 n` edges in which any two disjoint sets of at least `n/16` vertices are joined
   (`exists_sparse_expander`). Counting: for `π : Fin n × Fin 512 → Fin n` take the pairs
   `{u, π(u,j)}`; for two sets of size `s = ⌈n/16⌉` the functions with no arrow from the first
   to the second number `(n−s)^{512 s} n^{512 (n−s)}`; there are at most `4^n` pairs of sets; and
   `4^n (n−s)^{512 s} < n^{512 s}` because `16 (n−s) ≤ 15 n` and `4 · 15^32 < 16^32`.
3. **Blow-up of the 5-cycle** [`C5Part`]. On `2n − 1` vertices, join two vertices when their
   residues modulo 5 are consecutive (`c5Blowup`); this graph is triangle-free. For an injection
   `φ` of an expanding graph, the classes `X_r = {v : φ(v) ≡ r}` have at most `(2n+3)/5` elements,
   and two classes with consecutive residues cannot both have `s` elements unless an edge goes
   to an edge of the blow-up. At most two classes are large, so `n ≤ 2(2n+3)/5 + 3(s−1)`, which
   fails for `15 s < n + 9` (`c5Blowup_blocks`).
4. **Conclusion** [`PartIIPart`]. Adding a star makes the expanding graph connected, with at most
   `513 n` edges; it is not `3`-good, so `F n ≤ 513 n` for `n ≥ 82`. Parts (ii) and (iii) follow.

## 5. How to check

`Main.lean` was checked against Formal Conjectures at upstream commit `ea8e3e1` with Lean v4.33.1.
From the root of such a checkout, once the imported module is built:

```
lake env lean Attempts/Erdos1182/Main.lean
```

The checks were run in a working copy where `FormalConjectures.ErdosProblems.«1182»` was already
built. In a fresh checkout that module has to be built first, for example with
`lake build 'FormalConjectures.ErdosProblems.«1182»'` (this command was not run for these notes).

Result for the current file on 2026-11-28, 11:33 local time: exit code 0, no warnings, and 30 lines
`'Erdos1182.<name>' depends on axioms: [propext, Classical.choice, Quot.sound]`, among them
`erdos_1182_i`, `erdos_1182_ii` and `erdos_1182_iii`. `grep -c sorry Attempts/Erdos1182/Main.lean`
gives `0`. The file imports only `FormalConjectures.ErdosProblems.«1182»`, has 10469 lines and
SHA-256 `17abb88c75161ccd1455e49214a24a4181ab664adb80bf9bb8047155ab63438f`. The run took 159 s.

The earlier version with part (i) only was checked twice on the same day (01:58 and 10:35):
exit code 0, no warnings, 22 such lines; the runs took 154 s and 520 s (the machine was busy
during the second one).

The file contains no `axiom`, `native_decide`, `unsafe`, `implemented_by` or kernel-related
`set_option`; the only option is one `set_option maxHeartbeats 1600000 in`.

## 6. Local files that are not in the repository

The working copy used for this work keeps, outside version control (`.codex_cache/erdos-1182/`),
the Zenodo PDF and Lean archive of §2 (reference only; untrusted third-party content, never
compiled) and the output of the last check. They can be deleted; the DOI is in §2.

## 7. Not done

- No human review of the proofs or of the fit between the FC definitions and the problem
  (`PROOF.md` §12 lists what a reader should check).
- The FC file is unchanged: `erdos_1182.parts.i.answer` is still `sorry` there, the category of
  `erdos_1182.parts.i` is still `research open`, and the stubs of parts (ii) and (iii) and of the
  variants still end in `sorry`.
- FC variants not proved here: `befrs_lower` (`n + ⌊(2n+1)/15⌋ ≤ F n`), `befrs_upper`, `brandt`
  (`F n ≤ 84 n`), `nikiforov_rousseau` (`F n < 50 n`), `small_values`; `brandt_expects` is open.
- The version with parts (ii) and (iii) has not been submitted to erdosproblemaday.com; the
  submission of 2026-11-28 concerns part (i) only.
- `Main.lean` is one long file of 26 sections; it has not been split into modules of a Lake
  library.
- No explicit constants or thresholds for the upper bound for `f`.
