# Phase Retrieval and Pure-State Informational Completeness with 23 Vectors in `ℂ⁷` (Lean 4)

Author: Skyler Niedzielski ([@ChironTheCentaur](https://github.com/ChironTheCentaur)). Standalone Mathlib-only package, 2026-12-22.

> **AI disclosure.** The Lean proofs, exact-integer algebraic certificates, and verification scaffolding in this package were developed with AI assistance under the author's direction. Every proof in `Palomar/Solution.lean` and `PhaseRetrieval23C7/*` is checked from scratch by the Lean 4 kernel (`#print axioms` reports strictly Lean's three standard axioms: `propext`, `Classical.choice`, `Quot.sound` — zero `sorry` in proof-bearing files, zero `native_decide`, zero custom axioms, default `maxHeartbeats = 200000` and `maxRecDepth = 512`). `Palomar/Challenge.lean` is the Palomar statement file containing three deliberate `sorry` placeholders checked against `Palomar/Solution.lean`.

## Main Formalized Theorems (`Palomar/Challenge.lean` statements; proved in `Palomar/Solution.lean`)

1. **`phase_retrieval_23_vectors_C7`**: the explicit 23-vector Gaussian-integer conjugate-Vandermonde frame `vec23C7 : Fin 23 → ℂ⁷` (13 real integer nodes `{-6..6}`, 9 rotated-ray nodes `(1 + 2i) s` for `s ∈ {-6,-5,-4,-3,-2,-1,1,2,4}`, and `2i`) is phase-retrievable on `ℂ⁷`.
2. **`exists_phase_retrievable_frame_23_C7`**: `∃ Φ : Fin 23 → ℂ⁷, IsPhaseRetrievable7 Φ`, establishing the constructive upper bound `m_ℂ(7) ≤ 23 = 4 · 7 - 5 < 24 = 4d - 4` below the generic `4d - 4` bound of Conca–Edidin–Hering–Vinzant (2015).
3. **`pure_state_ic_23_C7`**: the 23 rank-one projectors of `vec23C7` are pure-state informationally complete on `ℂ⁷`.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
