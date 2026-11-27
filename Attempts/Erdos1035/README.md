# Erdős Problem 1035 — Lean-verified partial results (the problem remains open)

**Status: not solved.** The Formal Conjectures statement

```lean
theorem erdos_1035 :
    ∃ c > 0, ∀ n : ℕ, ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
      (∀ v, (G.degree v : ℝ) > (1 - c) * 2 ^ n) →
        (SimpleGraph.hypercube n).IsContained G
```

is neither proved nor refuted here. This folder contains partial results only.

## What is in `Main.lean`

One file, no `sorry`; `#print axioms` reports `propext`, `Classical.choice`, `Quot.sound` for every
theorem below (`decide +kernel` is used, `native_decide` is not). Namespace `Erdos1035Attempt`.

| Theorem | Statement |
|---|---|
| `exists_packing` | Sauer–Spencer: two graphs on `N` vertices with maximum degrees `d₁`, `d₂` and `2·d₁·d₂ < N` can be packed |
| `erdos_1035_inv_dim` | the statement of the problem with `c` replaced by `1 / (2n)` |
| `erdos_1035_bounded` | for every `n₀` some `c > 0` works for all `n ≤ n₀` |
| `erdos_1035_iff_eventually` | the statement ⟺ its "for all `n ≥ n₀`" form (the left side is checked by `rfl` against the type of `Erdos1035.erdos_1035`) |
| `erdos_1035_const_le` | a constant that works for all `n` satisfies `c ≤ 3/8` (`K₈ − (C₃ ⊔ C₅)` has no `Q₃`) |
| `erdos_1035_eventual_const_le` | a constant that works for all large `n` satisfies `c ≤ 1/2` |
| `threshold_three` | for `n = 3` the exact minimum-degree threshold is `6` |

Check (inside a `formal-conjectures` checkout, Lean `v4.33.1`, with the module
`FormalConjectures.ErdosProblems.«1035»` built):

```
lake env lean Attempts/Erdos1035/Main.lean
```

Expected output: seven lines `… depends on axioms: [propext, Classical.choice, Quot.sound]`, no errors,
no warnings.

## Computed, not formalized (`scripts/`, standard-library Python)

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

## Files

- `Main.lean` — the Lean development
- `NOTES.md` — working notes in Japanese: status, literature check, analysis of why known methods stop
  at `c = Θ(1/n)`, open points
- `scripts/` — the checks above with their logs

## Provenance

All mathematics, Lean code, scripts and text in this folder were produced by Claude Code (Anthropic) in
one autonomous session (models `claude-opus-5-5`, then `claude-fable-5-2`). The Lean file was compiled
and the scripts were run by the AI on the repository owner's machine. No human has independently
checked the mathematics.
