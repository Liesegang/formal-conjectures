# Erdős #1182 (i) — notes

**Status (2026-11-28): part (i) is proved in Lean in `Main.lean`.**

    theorem Erdos1182.erdos_1182_i :
        (fun n : ℕ => (f n : ℝ)) =Θ[Filter.atTop]
          fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log n)

`f` is `Erdos1182.f` of `FormalConjectures/ErdosProblems/1182.lean`. The file has no `sorry`, and
`#print axioms Erdos1182.erdos_1182_i` gives `[propext, Classical.choice, Quot.sound]` (§5).

A walk-through of the proof for human readers (in Japanese, not machine-checked) is in `PROOF.md`.

What this does and does not mean:

- The statement is checked by the Lean kernel against the Formal Conjectures definitions. That
  those definitions (`f`, `IsTriangleGood`, `SimpleGraph.graphRamsey`) say what the problem means
  was read by the author of these notes (§1), not by anyone else.
- The lower bound is BEFRS80, Theorem 2. The upper bound `f(n) ≪ n^{3/2} √(log n)` is not in the
  refereed literature as far as the searches of §2 found. The proof here was designed and written
  in one session by an AI (Claude) and has not been read by a human. The only evidence of its
  correctness is the kernel check.
- The Formal Conjectures stub `erdos_1182.parts.i` has the form `… =Θ[atTop] answer` with
  `answer := sorry`, so it cannot be closed literally. `Main.lean` checks mechanically
  (`erdos_1182_i_statement_with%`, after `FinalPart`) that `erdos_1182_i` is exactly that statement
  with `answer` replaced by `fun n ↦ (n : ℝ) ^ (3 / 2 : ℝ) * √(log n)`.
- Nothing under `FormalConjectures/` was changed.

## 1. The problem in FC terms

- `graphRamsey K3 G = sInf {N | ∀ C : SimpleGraph (Fin N), K3 ⊑ C ∨ G ⊑ Cᶜ}`.
- `IsTriangleGood G` (G on `Fin n`): `graphRamsey K3 G = 2n − 1`.
- `f n = sSup {|E(G)| : G connected on Fin n, IsTriangleGood G}`.
- Target `erdos_1182.parts.i`: an explicit `g` with `(fun n ↦ (f n : ℝ)) =Θ[atTop] g`.
- Answer: `g n = n^(3/2) · √(log n)`.

## 2. Sources (checked on 2026-11-27)

| Statement | Source | How checked |
|---|---|---|
| `R(K3,G) ≥ 2n−1` for connected G (colour `K_{n−1,n−1}` red) | BEFRS80 p.193 | Lean: `ramsey_ge` |
| `A n^{3/2} √log n < f(n) < B n^{5/3} (log n)^{2/3}` | BEFRS80, Theorem 2 (their `g`); scan `renyi.hu/~p_erdos/1980-04.pdf` | read p.199. Lower bound: `G = K_1 + H`, `H = t·K_s ∪` isolated vertices, `s ≈ √(n log n)`, via Ajtai–Komlós–Szemerédi. Lean: `f_lower`, `f_upper_befrs` |
| `r(K_s,G) ≥ c (m/log m)^{(s+1)/(s+3)}`; `s=3` gives `f(n) ≪ n^{3/2} log n` | Sudakov, SIAM J. Discrete Math. 21 (2007) 980–986, Thm 1.1, arXiv:0706.4102 | read (HTML). Lean: `exists_triangleFree_hitting`, `f_upper_sudakov` |
| "We think … `r(K3,G) ≥ c m^{2/3}/log^{1/3} m` for every graph G of size m" | Sudakov 2007, §3 | read; stated as a belief. Lean: `SudakovConjecture` (a definition; the general conjecture is not proved here, only the range needed for `f`) |
| `R(K3,G) ≥ c m^{2/3}/(log m)^{1/3}` and `f(n) = Θ(n^{3/2}√log n)` | "Minimum Ramsey numbers for graphs with a prescribed number of edges", author "Anonymous", Zenodo, DOI 10.5281/zenodo.22697303, v1, 2026-09-10 | read the 10-page PDF and the README of its Lean archive. **Unrefereed; by its own declaration AI-generated.** Its Lean archive assumes the Bennett–Bohman estimates for the triangle-free process as a hypothesis. Its code was not compiled (third-party code) and not used. |
| No refereed proof of the upper bound for `f` | web searches | nothing found |
| `erdosproblems.com/1182` | — | not read (its robots.txt asks AI agents not to) |

The strategy of the upper bound is that of the preprint (early triangle-free process, one-sided
control of the open pairs of every copy, union bound over embeddings, degree splitting); the
analysis of the process goes back to Bohman 2009 and Bennett–Bohman 2016. The difference: here the
concentration of the process is proved inside the file, in a finite and elementary form (§4).

## 3. What `Main.lean` proves (all with axioms `propext`, `Classical.choice`, `Quot.sound`)

| Theorem | Statement |
|---|---|
| `erdos_1182_i` | `(fun n ↦ (f n : ℝ)) =Θ[atTop] (fun n ↦ n^(3/2) * √(log n))` |
| `f_isBigO_upper`, `f_upper_sharp` | the upper bound, as `=O` and as `∃ B > 0, ∀ᶠ n, f n ≤ B n^(3/2) √(log n)` |
| `f_lower` | `∃ A > 0, ∀ᶠ n, A * n^(3/2) * √(log n) < f n` — same type as FC `erdos_1182.variants.f_lower` (`A = 1/257`, `n ≥ 2^24`) |
| `f_upper_sudakov` | `∃ B > 0, ∀ᶠ n, f n < B * n^(3/2) * log n` (`B = 341`, `n ≥ 2^10`) |
| `f_upper_befrs` | `∃ B > 0, ∀ᶠ n, f n < B * n^(5/3) * (log n)^(2/3)` — same type as FC `erdos_1182.variants.f_upper` |
| `tendsto_log_f_div_log` | `log (f n) / log n → 3/2` |
| `ramsey_ge` | `2n − 1 ≤ graphRamsey K3 G` for connected `G` — same type as FC `erdos_1182.variants.ramsey_ge` |
| `blockerStatement` | there is a constant `A ≥ 1` (the proof takes `A = 1000`) such that for all large `N`: every graph `H` with `1 ≤ k ≤ N` vertices, `Δ(H) ≤ N^{9/10}` and at least `A · k · √(N log N)` edges has a triangle-free graph on `N` vertices meeting all its copies |
| `ramsey3_lower_kim` | Kim's theorem `R(3,k) > c k²/log k`: `∃ c > 0, ∀ᶠ k, ¬ Ramsey3 ⌈c k²/log k⌉₊ k` (corollary, via `kim_of_f_upper`) |
| `f_isTheta_of_sudakovConjecture` | the conditional form (kept; no longer needed for part (i)) |

The thresholds "for all large `N`" in `blockerStatement` are astronomically large (the proof
uses `log N ≥ 10000`, `N^{1/200} ≥ 10^4` and non-explicit thresholds from `Filter.Eventually`);
the result is asymptotic only. The constant `B` of the upper bound is not explicit.

## 4. Outline of the proof of the upper bound

Sections of `Main.lean` in brackets.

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

## 5. How to check

`Main.lean` was checked against Formal Conjectures at upstream commit `ea8e3e1` with Lean v4.33.1.
From the root of such a checkout, once the imported module is built:

```
lake env lean Attempts/Erdos1182/Main.lean
```

The checks were run in a working copy where `FormalConjectures.ErdosProblems.«1182»` was already
built. In a fresh checkout that module has to be built first, for example with
`lake build 'FormalConjectures.ErdosProblems.«1182»'` (this command was not run for these notes).

Results on 2026-11-28 (two runs, 01:58 and 10:35 local time): exit code 0, no warnings, and 22 lines
`'Erdos1182.<name>' depends on axioms: [propext, Classical.choice, Quot.sound]`, the last one for
`Erdos1182.erdos_1182_i`. `grep -c sorry Attempts/Erdos1182/Main.lean` gives `0`. The file imports
only `FormalConjectures.ErdosProblems.«1182»` and has 9789 lines. The runs took 154 s and 520 s
(the machine was busy during the second one).

The file contains no `axiom`, `native_decide`, `unsafe`, `implemented_by` or kernel-related
`set_option`; the only option is one `set_option maxHeartbeats 1600000 in`.

## 6. Local files that are not in the repository

The working copy used for this work keeps, outside version control (`.codex_cache/erdos-1182/`),
the Zenodo PDF and Lean archive of §2 (reference only; untrusted third-party content, never
compiled) and the output of the last check. They can be deleted; the DOI is in §2.

## 7. Not done

- No human review of the proof or of the fit between the FC definitions and the problem
  (`PROOF.md` §12 lists what a reader should check).
- The FC file is unchanged: `erdos_1182.parts.i.answer` is still `sorry` there, and the category
  of `erdos_1182.parts.i` is still `research open`.
- `Main.lean` is one long file of 22 sections; it has not been split into modules of a Lake
  library.
- No explicit constants or thresholds for the upper bound.
