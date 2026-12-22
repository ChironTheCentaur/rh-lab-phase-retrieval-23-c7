/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import PhaseRetrieval23C7

/-!
# Solution: Phase Retrieval and Pure-State Informational Completeness with 23 Vectors in `ℂ⁷`
-/

set_option autoImplicit false

@[expose] public section

namespace PhaseRetrieval23C7Challenge

abbrev C7 := Fin 7 → ℂ

abbrev Mat7 := Fin 7 → Fin 7 → ℂ

/-- Standard Hermitian inner product `⟨u, v⟩ = ∑ conj(u j) * v j` on `ℂ⁷`. -/
def hinner7 (u v : C7) : ℂ := ∑ j : Fin 7, star (u j) * v j

/-- Phaseless squared-magnitude measurement map `x ↦ (|⟨Φ r, x⟩|²)`. -/
noncomputable def phaseMeas7 {m : ℕ} (Φ : Fin m → C7) (x : C7) : Fin m → ℝ :=
  fun r => ‖hinner7 (Φ r) x‖ ^ 2

/-- A frame `Φ : Fin m → ℂ⁷` is phase-retrievable if equal phaseless measurements determine
every vector up to a global unit-modulus phase `θ ∈ ℂ` (`‖θ‖ = 1`). -/
def IsPhaseRetrievable7 {m : ℕ} (Φ : Fin m → C7) : Prop :=
  ∀ x y : C7, phaseMeas7 Φ x = phaseMeas7 Φ y → ∃ θ : ℂ, ‖θ‖ = 1 ∧ y = fun j => θ * x j

/-- Rank-one Hermitian outer product `|x⟩⟨x| = x x*` on `ℂ⁷`. -/
def outer7 (x : C7) : Mat7 := fun j k => x j * star (x k)

/-- Pure-state informationally complete (IC) rank-one measurement property in `ℂ⁷`: equal
Born-rule probabilities `|⟨Φ r, x⟩|²` uniquely determine the pure state `|x⟩⟨x|`. -/
def IsPureStateIC7 {m : ℕ} (Φ : Fin m → C7) : Prop :=
  ∀ x y : C7, phaseMeas7 Φ x = phaseMeas7 Φ y → outer7 x = outer7 y

/-- Conjugate Vandermonde vector `vand7 z = (1, z̄, z̄², z̄³, z̄⁴, z̄⁵, z̄⁶) ∈ ℂ⁷`. -/
def vand7 (z : ℂ) : C7 := fun j => star z ^ (j : ℕ)

/-- The `23` explicit Gaussian-integer nodes in `ℂ`:
`13` real integers `{-6..6}`, `9` nodes `(1 + 2i) s` for `s ∈ {-6,-5,-4,-3,-2,-1,1,2,4}`,
and `1` purely imaginary node `2i`. -/
def pts23C7 : Fin 23 → ℂ :=
  ![(-6 : ℂ), -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6,
    (1 + 2 * Complex.I) * (-6), (1 + 2 * Complex.I) * (-5),
    (1 + 2 * Complex.I) * (-4), (1 + 2 * Complex.I) * (-3),
    (1 + 2 * Complex.I) * (-2), (1 + 2 * Complex.I) * (-1),
    (1 + 2 * Complex.I) * 1, (1 + 2 * Complex.I) * 2,
    (1 + 2 * Complex.I) * 4, 2 * Complex.I]

/-- The explicit `23`-vector phase-retrievable frame in `ℂ⁷`. -/
def vec23C7 : Fin 23 → C7 := fun r => vand7 (pts23C7 r)

theorem phase_retrieval_23_vectors_C7 : IsPhaseRetrievable7 vec23C7 :=
  PhaseRetrieval23C7.PhaseRetrieval23C7.phase_retrieval_23_vectors_C7

theorem exists_phase_retrievable_frame_23_C7 : ∃ Φ : Fin 23 → C7, IsPhaseRetrievable7 Φ :=
  PhaseRetrieval23C7.PhaseRetrieval23C7.exists_phase_retrievable_frame_23_C7

theorem pure_state_ic_23_C7 : IsPureStateIC7 vec23C7 :=
  PhaseRetrieval23C7.PhaseRetrieval23C7.pure_state_ic_23_C7

end PhaseRetrieval23C7Challenge
