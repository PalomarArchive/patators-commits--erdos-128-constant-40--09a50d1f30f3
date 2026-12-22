# Unconditional `1/40` Sparse-Halves Bound for Erdős Problem #128 in Lean 4

**Author:** Aleksei Voskresenskii (ORCID: [0009-0001-8385-9704](https://orcid.org/0009-0001-8385-9704))  
**Companion Paper (Zenodo DOI):** [10.5281/zenodo.25498789](https://doi.org/10.5281/zenodo.25498789)  
**License:** Apache-2.0  
**Lean Toolchain:** `leanprover/lean4:v4.35.0-rc2` + Mathlib (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`)

## Overview

[Erdős Problem #128](https://www.erdosproblems.com/128) (Erdős–Rousseau, 1993; \$250 prize) asks whether every finite graph $G = (V, E)$ on $n$ vertices whose induced subgraphs on at least $\lfloor n/2 \rfloor$ vertices (`2 * |V'| + 1 ≥ n`) each contain strictly more than $n^2 / 50$ edges must contain a triangle.

Prior milestones include:
- **Keevash & Sudakov (2006):** Proved the $1/50 + o(1)$ bound asymptotically when $e(G) \le n^2 / 12$ or $e(G) \ge n^2 / 5$.
- **Razborov (2022):** Proved an unconditional asymptotic bound of $27/1024 + o(1) \approx 0.026367$ (`C ≈ 37.926`).
- **Wiseman (Dec 4, 2026, `PALOMAR-2026-12-04-000057`):** Proved an unconditional all-finite-$n$ bound of **`1/39`** ($\approx 0.025641$) in Lean 4 via 6-vertex homomorphism flags.

This repository proves the improved unconditional all-finite-$n$ bound **`1/40` (`0.025000`)** with **zero asymptotic $o(n^2)$ error** for every finite $n \ge 0$, matching the exact declaration convention of [`FormalConjectures/ErdosProblems/128.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/128.lean):

```lean
theorem erdos_128_constant_40 (V : Type) [Fintype V] (G : SimpleGraph V)
    (hdense : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      40 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    ¬ G.CliqueFree 3
```

In addition, [`Erdos128Const40/Erdos128Base.lean`](Erdos128Const40/Erdos128Base.lean) establishes an elementary **exact finite-$n$ counterpart** to Keevash and Sudakov's (2006) asymptotic $e(G) \le n^2 / 12$ sparse-regime bound for **triangle-free graphs** (`erdos_128_exact_50_edge_le_twelfth`, proved in contrapositive `¬ G.CliqueFree 3` form for all finite $n \ge 0$ satisfying $12 \cdot e(G) \le n^2$ with zero $o(n^2)$ error; whether this exact finite-size form previously appeared in the literature is unknown).

## Architecture

1. **`Challenge.lean` / `Solution.lean`**: Canonical challenge and complete proof entrypoint for `Erdos128.erdos_128_constant_40`.
2. **`Erdos128Const40/Erdos128Base.lean`**: Concave fractional-to-integral subset rounding (`exists_finset_card_two_mul_edges_le_weighted`), exact all-finite-$n$ $1/50$ sparse-halves proofs for triangle-free graphs in both wings $12 \cdot e(G) \le n^2$ (`erdos_128_exact_50_edge_le_twelfth`) and $5 \cdot e(G) \ge n^2$ (`erdos_128_exact_50_edge_dense`), the $C = 40$ triangle-free degree cap $500 \deg(v) \le 181 n$ ($D = 181/500$), and simplicial mesh covering lemmas.
3. **`Erdos128Const40/Flag7DefsInit.lean`, `Flag7Defs.lean`, `Flag7GraphLemmas.lean`**: Complete 7-vertex ($V^7$, 5040-element $S_7$) homomorphism-flag infrastructure classifying all $133,501$ labeled 7-vertex triangle-free graphs into $107$ canonical orbits, with four $S_7$ coset decompositions ($70 \times 72$, $105 \times 48$, $210 \times 24$, $21 \times 240$) and exact fractional half-density quadratic inequalities on edges and non-edges.
4. **`Erdos128Const40/Flag7CertEngineInit.lean`, `Flag7CertSuiteInit.lean`, `Flag7FastCheckInit.lean`, `Flag7EngineA.lean`, `Flag7EngineEdNe.lean`, `Flag7EngineB.lean`**: Exact signed-natural-number (`PN`) certificate engine, zero-loose-bvar closed binary-tree (`BVec`) kernel evaluation combinators, and complete soundness proofs on $V^7$ of 18 symmetry-folded SOS blocks (`R1`, `R3`, `R5`), exact $p$-dependent 3-root and 5-root subset cuts, 6-vertex conditional degree caps, and **10-term triangular / 20-term tetrahedral polar-blossom simplicial-Bernstein cubic pair cuts** (`Ed3Cert` on $M_{\mathrm{sub}} = 8$ sub-triangles and `Ne3Cert` on $6 K_{\mathrm{sub}}^3$ Kuhn–Freudenthal sub-tetrahedra at $K_{\mathrm{sub}} = 5$), culminating in `flag7_slice_contra`.
5. **`Erdos128Const40/Flag7CertS01.lean` .. `Flag7CertS24.lean`**: 24 exact integer dual certificates covering $33 n^2 \le 400 e(G) \le 80 n^2$ ($e(G)/n^2 \in [0.0825, 0.2000]$), verified strictly in the Lean 4 kernel via `by decide` (`0 native_decide`).

## Build Instructions

```bash
lake build Challenge Solution
```
