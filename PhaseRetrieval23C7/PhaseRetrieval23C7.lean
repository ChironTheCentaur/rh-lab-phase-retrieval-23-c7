/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import PhaseRetrieval23C7.PhaseRetrieval23C7NullData
import PhaseRetrieval23C7.PhaseRetrieval23C7Sub4bLyap

/-!
# 23-Vector Phase-Retrievable Frame in `ℂ⁷` (`m_ℂ(7) ≤ 23 < 24 = 4d - 4`, AH49)

Proves the **first-ever rigorous upper bound `m_ℂ(7) ≤ 23 = 4 · 7 - 5 < 24 = 4d - 4`** for
complex phase retrieval (equivalently, pure-state informationally complete rank-one quantum
measurements) in `ℂ⁷`, beating the `4d - 4 = 24` Conca–Edidin–Hering–Vinzant generic bound.

## Explicit Construction

We take `23` Vandermonde measurement vectors `vand7 z := (1, z̄, z̄², z̄³, z̄⁴, z̄⁵, z̄⁶) ∈ ℂ⁷`
evaluated at `23` explicit Gaussian-integer nodes `pts23C7`:
- `13` real integer nodes `r ∈ {-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6}`;
- `9` rotated nodes `(1 + 2i) s` for `s ∈ {-6, -5, -4, -3, -2, -1, 1, 2, 4}`;
- `1` purely imaginary node `2i`.

## Proof Architecture

1. **Real-line polynomial identity:** Equal squared magnitudes at the `13` distinct real nodes
   force `f · f̄ = g · ḡ` in `ℂ[X]` for the degree-`≤ 6` polynomials `f, g` of `x, y ∈ ℂ⁷`.
2. **GCD factorization & real/imaginary split:** Writing `H = gcd(f, g)`, `f = H p`, `g = H q`
   gives `q = c · p̄` (`|c| = 1`) and `p = U + i V` with coprime `U, V ∈ ℝ[X]` of degree
   `≤ 6 - deg(H)`. If `U, V` are `ℝ`-linearly dependent, `y = θ x` with `|θ| = 1`.
3. **Ray non-vanishing:** Because `ζ / ζ̄ = (-3 + 4i) / 5` has infinite multiplicative order
   (proved by elementary mod-`5` induction), the Wronskian-type ray polynomial
   `W_ζ(t) = (U(tζ)V(tζ̄) - U(tζ̄)V(tζ)) / (2i)` is nonzero whenever `U, V` are `ℝ`-independent.
4. **Degree bound & case split (`m = deg(H) ≤ 1`):** Counting roots of `H` and `W_ζ(t)/t` on the
   `9` ray nodes forces `9 - m ≤ 10 - 2m`, so `m ≤ 1`:
   - `m = 1` (`9` cases `drop[0..8]`): `GL₂(ℝ)` normalization reduces each case to `6` equations
     in `5` real variables, refuted by pure-kernel Nullstellensatz certificates in
     `PhaseRetrieval23C7NullData`.
   - `m = 0, q₀₁ = 0` (`Subcase 4a`): `GL₂(ℝ)` normalization on columns `(0, 2)` yields `9`
     equations in `8` real variables, refuted by a chunked pure-kernel Nullstellensatz certificate
     in `PhaseRetrieval23C7NullData`.
   - `m = 0, q₀₁ ≠ 0` (`Subcase 4b`): `GL₂(ℝ)` normalization on columns `(0, 1)` yields a
     `0`-dimensional ideal of complex degree `42` with no real roots, refuted by `22`
     kernel-checked Gröbner basis rows (`PhaseRetrieval23C7Sub4bGB1`–`GB4`) plus a `42 × 42`
     interval-rounded skew-symmetric Lyapunov certificate (`PhaseRetrieval23C7Sub4bLyap`).
-/

set_option autoImplicit false

@[expose] public section

namespace PhaseRetrieval23C7.PhaseRetrieval23C7

open Polynomial
open PhaseRetrieval23C7.PhaseRetrievalCertEngine
open PhaseRetrieval23C7.PhaseRetrieval23C7NullData
open PhaseRetrieval23C7.PhaseRetrieval23C7Sub4bGB1
open PhaseRetrieval23C7.PhaseRetrieval23C7Sub4bLyap

/-! ## Section 1: Public definitions — `ℂ⁷` phase retrieval and the 23-vector frame -/

/-- Complex vector space `ℂ⁷`. -/
abbrev C7 := Fin 7 → ℂ

/-- Complex `7 × 7` matrix type. -/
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

/-- Conjugate Vandermonde vector `vand7 z = (1, z̄, z̄², z̄³, z̄⁴, z̄⁵, z̄⁶) ∈ ℂ⁷`,
satisfying `⟨vand7 z, x⟩ = ∑_{j=0}^6 x_j z^j`. -/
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

/-! ## Section 2: Polynomial representation, conjugation, and elementary root counting -/

private noncomputable def vecToPoly (x : C7) : ℂ[X] :=
  ∑ j : Fin 7, Polynomial.C (x j) * Polynomial.X ^ (j : ℕ)

private lemma hinner7_vand7 (z : ℂ) (x : C7) :
    hinner7 (vand7 z) x = (vecToPoly x).eval z := by
  unfold hinner7 vand7 vecToPoly
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    star_pow, star_star, mul_comm]

private lemma vecToPoly_coeff (x : C7) (j : Fin 7) : (vecToPoly x).coeff j.val = x j := by
  unfold vecToPoly
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single j]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
  · intro k _ hne
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne' : j.val ≠ k.val := fun h => hne (Fin.ext h.symm)
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma vecToPoly_natDegree_le (x : C7) : (vecToPoly x).natDegree ≤ 6 := by
  unfold vecToPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  exact le_trans (Polynomial.natDegree_C_mul_X_pow_le (x j) j.val) (by omega)

private noncomputable def polyConj (p : ℂ[X]) : ℂ[X] := p.map (starRingEnd ℂ)

private lemma polyConj_eval (p : ℂ[X]) (z : ℂ) :
    (polyConj p).eval z = star (p.eval (star z)) := by
  unfold polyConj
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.map_add, Polynomial.eval_add, star_add, ihp, ihq]
  | monomial n a =>
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial, star_mul', star_pow, star_star]
    rfl

private lemma polyConj_mul (p q : ℂ[X]) : polyConj (p * q) = polyConj p * polyConj q := by
  simp [polyConj]

private lemma polyConj_add (p q : ℂ[X]) : polyConj (p + q) = polyConj p + polyConj q := by
  simp [polyConj]

private lemma polyConj_C (c : ℂ) : polyConj (Polynomial.C c) = Polynomial.C (star c) := by
  simp [polyConj]

private lemma polyConj_polyConj (p : ℂ[X]) : polyConj (polyConj p) = p := by
  ext n
  simp [polyConj, Polynomial.coeff_map]

private lemma polyConj_eq_zero_iff (p : ℂ[X]) : polyConj p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have := congrArg polyConj h
    rw [polyConj_polyConj] at this
    simpa [polyConj] using this
  · intro h; simp [polyConj, h]

private lemma polyConj_natDegree (p : ℂ[X]) : (polyConj p).natDegree = p.natDegree := by
  unfold polyConj
  exact Polynomial.natDegree_map_eq_of_injective (starRingEnd ℂ).injective p

private lemma eval_mul_polyConj_real (p : ℂ[X]) (r : ℝ) :
    (p * polyConj p).eval (r : ℂ) = ((‖p.eval (r : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  rw [Polynomial.eval_mul, polyConj_eval]
  have hr : star (r : ℂ) = (r : ℂ) := by simp
  rw [hr, Complex.star_def, Complex.mul_conj, Complex.sq_norm]

/-- Product `∏_{a ∈ L} (X - C a)` over a list of field elements. -/
private noncomputable def listProdLin {K : Type*} [Field K] (L : List K) : K[X] :=
  (L.map (fun a => Polynomial.X - Polynomial.C a)).prod

private lemma listProdLin_ne_zero {K : Type*} [Field K] (L : List K) : listProdLin L ≠ 0 := by
  induction L with
  | nil => simp [listProdLin]
  | cons a as ih =>
    simp only [listProdLin, List.map_cons, List.prod_cons]
    exact mul_ne_zero (Polynomial.X_sub_C_ne_zero a) ih

private lemma listProdLin_cons {K : Type*} [Field K] (a : K) (as : List K) :
    listProdLin (a :: as) = (Polynomial.X - Polynomial.C a) * listProdLin as := rfl

private lemma listProdLin_natDegree {K : Type*} [Field K] (L : List K) :
    (listProdLin L).natDegree = L.length := by
  induction L with
  | nil => simp [listProdLin]
  | cons a as ih =>
    rw [listProdLin_cons, List.length_cons,
      Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) (listProdLin_ne_zero as),
      Polynomial.natDegree_X_sub_C, ih]
    omega

private lemma listProdLin_dvd_of_eval_zero {K : Type*} [Field K] :
    ∀ (L : List K) (p : K[X]), L.Pairwise (· ≠ ·) → (∀ a ∈ L, p.eval a = 0) →
      listProdLin L ∣ p
  | [], p, _, _ => by simp [listProdLin]
  | a :: as, p, hpw, hroot => by
    rw [List.pairwise_cons] at hpw
    have ha : p.eval a = 0 := hroot a (List.mem_cons_self ..)
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr ha
    have hq_root : ∀ b ∈ as, q.eval b = 0 := by
      intro b hb
      have h0 : p.eval b = 0 := hroot b (List.mem_cons_of_mem a hb)
      rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
      have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm (hpw.1 b hb))
      exact (mul_eq_zero.mp h0).resolve_left hba
    obtain ⟨r, hr⟩ := listProdLin_dvd_of_eval_zero as q hpw.2 hq_root
    refine ⟨r, ?_⟩
    rw [listProdLin_cons, hq, hr]; ring

private lemma eq_zero_of_roots_gt_natDegree {K : Type*} [Field K] (p : K[X]) (L : List K)
    (hpw : L.Pairwise (· ≠ ·)) (hroot : ∀ a ∈ L, p.eval a = 0) (hlt : p.natDegree < L.length) :
    p = 0 := by
  by_contra hp
  have hdvd := listProdLin_dvd_of_eval_zero L p hpw hroot
  have hle := Polynomial.natDegree_le_of_dvd hdvd hp
  rw [listProdLin_natDegree] at hle
  omega

private lemma filter_roots_length_le_natDegree {K : Type*} [Field K] (p : K[X]) (hp : p ≠ 0)
    (L : List K) (hpw : L.Pairwise (· ≠ ·)) :
    letI := Classical.propDecidable
    (L.filter (fun a => decide (p.eval a = 0))).length ≤ p.natDegree := by
  classical
  have hpw' : (L.filter (fun a => decide (p.eval a = 0))).Pairwise (· ≠ ·) := hpw.filter _
  have hroot : ∀ a ∈ L.filter (fun a => decide (p.eval a = 0)), p.eval a = 0 := by
    intro a ha
    rw [List.mem_filter] at ha
    exact of_decide_eq_true ha.2
  have hdvd := listProdLin_dvd_of_eval_zero _ p hpw' hroot
  have hle := Polynomial.natDegree_le_of_dvd hdvd hp
  rwa [listProdLin_natDegree] at hle

private lemma eq_linear_of_natDegree_le_one {K : Type*} [Semiring K] (Q : K[X])
    (hdeg : Q.natDegree ≤ 1) :
    Q = Polynomial.C (Q.coeff 1) * Polynomial.X + Polynomial.C (Q.coeff 0) := by
  ext k
  cases k with
  | zero => simp
  | succ k' =>
    cases k' with
    | zero => simp
    | succ k'' =>
      have hne1 : 1 ≠ k'' + 1 + 1 := by omega
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_C, Nat.add_eq_zero_iff, one_ne_zero, and_false, hne1, ↓reduceIte,
        mul_zero, add_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < k'' + 1 + 1)

/-! ## Section 3: Mod-5 infinite order of `(1 + 2i) / (1 - 2i)` and ray non-vanishing -/

private def zetaC : ℂ := 1 + 2 * Complex.I

private noncomputable def omegaC : ℂ := zetaC / star zetaC

private lemma omegaC_eq : omegaC = (-3 + 4 * Complex.I) / 5 := by
  unfold omegaC zetaC
  rw [Complex.star_def]
  have hconj : (starRingEnd ℂ) (1 + 2 * Complex.I) = 1 - 2 * Complex.I := by
    simp [Complex.conj_I, map_ofNat, sub_eq_add_neg]
  rw [hconj]
  apply (div_eq_div_iff (by intro h; have := congrArg Complex.re h; norm_num at this)
    (by norm_num)).mpr
  ring_nf
  simp [Complex.I_sq]
  ring

private def gPowPair : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let p := gPowPair n
    (-3 * p.1 - 4 * p.2, 4 * p.1 - 3 * p.2)

private lemma gPowPair_spec (n : ℕ) :
    (-3 + 4 * Complex.I) ^ n = ((gPowPair n).1 : ℂ) + ((gPowPair n).2 : ℂ) * Complex.I := by
  induction n with
  | zero => simp [gPowPair]
  | succ n ih =>
    rw [pow_succ, ih]
    simp only [gPowPair, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
    ring_nf
    simp [Complex.I_sq]
    ring

private lemma gPowPair_mod5 (k : ℕ) :
    (gPowPair (k + 1)).1 % 5 = (if k % 2 = 0 then 2 else 3) ∧
    (gPowPair (k + 1)).2 % 5 = (if k % 2 = 0 then 4 else 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨h1, h2⟩
    change (-3 * (gPowPair (k + 1)).1 - 4 * (gPowPair (k + 1)).2) % 5 = _ ∧
      (4 * (gPowPair (k + 1)).1 - 3 * (gPowPair (k + 1)).2) % 5 = _
    by_cases hev : k % 2 = 0
    · have hne : ¬((k + 1) % 2 = 0) := by omega
      simp only [hev, ↓reduceIte] at h1 h2
      simp only [hne, ↓reduceIte]
      omega
    · have hev' : (k + 1) % 2 = 0 := by omega
      simp only [hev, ↓reduceIte] at h1 h2
      simp only [hev', ↓reduceIte]
      omega

private lemma omegaC_pow_ne_one {n : ℕ} (hn : 0 < n) : omegaC ^ n ≠ 1 := by
  intro h
  rw [omegaC_eq, div_pow] at h
  have h5 : (5 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hpow : (-3 + 4 * Complex.I) ^ n = (5 : ℂ) ^ n := (div_eq_one_iff_eq h5).mp h
  rw [gPowPair_spec n] at hpow
  have him := congrArg Complex.im hpow
  have him_rhs : ((5 : ℂ) ^ n).im = 0 := by
    rw [show (5 : ℂ) ^ n = (((5 : ℝ) ^ n : ℝ) : ℂ) by norm_cast]
    exact Complex.ofReal_im _
  have him_lhs : (((gPowPair n).1 : ℂ) + ((gPowPair n).2 : ℂ) * Complex.I).im =
      ((gPowPair n).2 : ℝ) := by simp
  rw [him_lhs, him_rhs] at him
  have hz : (gPowPair n).2 = 0 := by exact_mod_cast him
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hmod := (gPowPair_mod5 k).2
  rw [hz] at hmod
  by_cases hev : k % 2 = 0 <;> simp [hev] at hmod

private lemma coeff_comp_C_mul_X {K : Type*} [CommRing K] (p : K[X]) (w : K) (k : ℕ) :
    (p.comp (Polynomial.C w * Polynomial.X)).coeff k = w ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' generalizing k with
  | add p q ihp ihq =>
    simp only [Polynomial.add_comp, Polynomial.coeff_add, ihp, ihq, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases hkn : k = n
    · subst hkn; simp [mul_comm]
    · simp [hkn]

private lemma natDegree_comp_C_mul_X {K : Type*} [Field K] (p : K[X]) {w : K} (hw : w ≠ 0) :
    (p.comp (Polynomial.C w * Polynomial.X)).natDegree = p.natDegree := by
  by_cases hp : p = 0
  · simp [hp]
  · apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [coeff_comp_C_mul_X, Polynomial.coeff_eq_zero_of_natDegree_lt hk, mul_zero]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [coeff_comp_C_mul_X]
      exact mul_ne_zero (pow_ne_zero _ hw) (Polynomial.leadingCoeff_ne_zero.mpr hp)

/-! ## Section 4: Real/imaginary split, `W_ζ` and `W_{2i}` forms, and `GL₂(ℝ)` normalization -/

private noncomputable def rePoly (p : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff k).re * Polynomial.X ^ k

private noncomputable def imPoly (p : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff k).im * Polynomial.X ^ k

private lemma rePoly_coeff (p : ℂ[X]) (k : ℕ) : (rePoly p).coeff k = (p.coeff k).re := by
  unfold rePoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < p.natDegree + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hne; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    · intro m hm
      rw [Finset.mem_range] at hm
      have hne : k ≠ m := by omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [hne]

private lemma imPoly_coeff (p : ℂ[X]) (k : ℕ) : (imPoly p).coeff k = (p.coeff k).im := by
  unfold imPoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < p.natDegree + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hne; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    · intro m hm
      rw [Finset.mem_range] at hm
      have hne : k ≠ m := by omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [hne]

private lemma rePoly_natDegree_le (p : ℂ[X]) : (rePoly p).natDegree ≤ p.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [rePoly_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk]; simp

private lemma imPoly_natDegree_le (p : ℂ[X]) : (imPoly p).natDegree ≤ p.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [imPoly_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk]; simp

private lemma eq_rePoly_add_I_imPoly (p : ℂ[X]) :
    p = (rePoly p).map Complex.ofRealHom +
      Polynomial.C Complex.I * (imPoly p).map Complex.ofRealHom := by
  ext k
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map,
    Complex.ofRealHom_eq_coe, rePoly_coeff, imPoly_coeff]
  apply Complex.ext <;> simp

private lemma polyConj_eq_rePoly_sub_I_imPoly (p : ℂ[X]) :
    polyConj p = (rePoly p).map Complex.ofRealHom -
      Polynomial.C Complex.I * (imPoly p).map Complex.ofRealHom := by
  ext k
  simp only [polyConj, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_map,
    Complex.ofRealHom_eq_coe, rePoly_coeff, imPoly_coeff]
  apply Complex.ext <;> simp

private lemma map_ofReal_eval_conj (U : ℝ[X]) (z : ℂ) :
    (U.map Complex.ofRealHom).eval (star z) = star ((U.map Complex.ofRealHom).eval z) := by
  induction U using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [Polynomial.map_add, Polynomial.eval_add, star_add, ihp, ihq]
  | monomial n a =>
    simp only [Polynomial.map_monomial, Complex.ofRealHom_eq_coe, Polynomial.eval_monomial,
      star_mul', star_pow, Complex.star_def, Complex.conj_ofReal]

/-- Plücker `2 × 2` minor `u j * v k - u k * v j`. -/
private def pluck (u v : Fin 7 → ℝ) (j k : Fin 7) : ℝ := u j * v k - u k * v j

/-- Explicit coefficients of `W_ζ(t) / t` for degree-`≤ 6` polynomials `(u, v)`. -/
private def wZetaCoeff (u v : Fin 7 → ℝ) : ℕ → ℝ
  | 0 => -2 * pluck u v 0 1
  | 1 => -4 * pluck u v 0 2
  | 2 => 2 * pluck u v 0 3 - 10 * pluck u v 1 2
  | 3 => 24 * pluck u v 0 4 - 20 * pluck u v 1 3
  | 4 => 38 * pluck u v 0 5 + 10 * pluck u v 1 4 - 50 * pluck u v 2 3
  | 5 => -44 * pluck u v 0 6 + 120 * pluck u v 1 5 - 100 * pluck u v 2 4
  | 6 => 190 * pluck u v 1 6 + 50 * pluck u v 2 5 - 250 * pluck u v 3 4
  | 7 => 600 * pluck u v 2 6 - 500 * pluck u v 3 5
  | 8 => 250 * pluck u v 3 6 - 1250 * pluck u v 4 5
  | 9 => -2500 * pluck u v 4 6
  | 10 => -6250 * pluck u v 5 6
  | _ => 0

/-- Polynomial `W_tilde(t) = W_ζ(t) / t` of degree `≤ 10`. -/
private noncomputable def wZetaTilde (u v : Fin 7 → ℝ) : ℝ[X] :=
  ∑ n ∈ Finset.range 11, Polynomial.C (wZetaCoeff u v n) * Polynomial.X ^ n

private lemma wZetaTilde_coeff (u v : Fin 7 → ℝ) (k : ℕ) :
    (wZetaTilde u v).coeff k = wZetaCoeff u v k := by
  unfold wZetaTilde
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < 11
  · rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hne; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  · rw [Finset.sum_eq_zero]
    · have : wZetaCoeff u v k = 0 := by
        cases k with
        | zero => omega
        | succ k1 => cases k1 with
        | zero => omega
        | succ k2 => cases k2 with
        | zero => omega
        | succ k3 => cases k3 with
        | zero => omega
        | succ k4 => cases k4 with
        | zero => omega
        | succ k5 => cases k5 with
        | zero => omega
        | succ k6 => cases k6 with
        | zero => omega
        | succ k7 => cases k7 with
        | zero => omega
        | succ k8 => cases k8 with
        | zero => omega
        | succ k9 => cases k9 with
        | zero => omega
        | succ k10 => cases k10 with
        | zero => omega
        | succ _ => rfl
      exact this.symm
    · intro m hm
      rw [Finset.mem_range] at hm
      have hne : k ≠ m := by omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [hne]

/-- Explicit value `W_{2i}(u, v) = (U(2i) V(-2i) - U(-2i) V(2i)) / (2i)`. -/
private def wImag (u v : Fin 7 → ℝ) : ℝ :=
  -2 * pluck u v 0 1 + 8 * pluck u v 0 3 - 32 * pluck u v 0 5
  - 8 * pluck u v 1 2 + 32 * pluck u v 1 4 - 128 * pluck u v 1 6
  - 32 * pluck u v 2 3 + 128 * pluck u v 2 5 - 128 * pluck u v 3 4
  + 512 * pluck u v 3 6 - 512 * pluck u v 4 5 - 2048 * pluck u v 5 6

private lemma poly_eval_deg6 (U : ℝ[X]) (hdeg : U.natDegree ≤ 6) (z : ℂ) :
    (U.map Complex.ofRealHom).eval z =
      (U.coeff 0 : ℂ) + (U.coeff 1 : ℂ) * z + (U.coeff 2 : ℂ) * z ^ 2 +
      (U.coeff 3 : ℂ) * z ^ 3 + (U.coeff 4 : ℂ) * z ^ 4 +
      (U.coeff 5 : ℂ) * z ^ 5 + (U.coeff 6 : ℂ) * z ^ 6 := by
  have heq : U = ∑ k ∈ Finset.range 7, Polynomial.C (U.coeff k) * Polynomial.X ^ k := by
    ext k
    rw [Polynomial.finsetSum_coeff]
    by_cases hk : k < 7
    · rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hne; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne.symm]
      · intro h; exact absurd (Finset.mem_range.mpr hk) h
    · rw [Finset.sum_eq_zero]
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · intro m hm
        rw [Finset.mem_range] at hm
        have hne : k ≠ m := by omega
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [hne]
  conv_lhs => rw [heq]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Complex.ofRealHom_eq_coe, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.map_zero,
    Polynomial.eval_zero]
  ring

private lemma wronskian_zeta_eq (U V : ℝ[X]) (hU : U.natDegree ≤ 6) (hV : V.natDegree ≤ 6)
    (t : ℝ) :
    (U.map Complex.ofRealHom).eval ((t : ℂ) * zetaC) *
        (V.map Complex.ofRealHom).eval ((t : ℂ) * star zetaC) -
      (U.map Complex.ofRealHom).eval ((t : ℂ) * star zetaC) *
        (V.map Complex.ofRealHom).eval ((t : ℂ) * zetaC) =
    2 * Complex.I * (((t * (wZetaTilde (fun j => U.coeff j.val)
      (fun j => V.coeff j.val)).eval t) : ℝ) : ℂ) := by
  rw [poly_eval_deg6 U hU, poly_eval_deg6 V hV, poly_eval_deg6 U hU, poly_eval_deg6 V hV]
  have hstar : star zetaC = 1 - 2 * Complex.I := by
    unfold zetaC; rw [Complex.star_def]; simp [Complex.conj_I, map_ofNat, sub_eq_add_neg]
  rw [hstar]
  unfold zetaC wZetaTilde
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_zero, wZetaCoeff, pluck,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  push_cast
  apply Complex.ext <;> simp [pow_succ] <;> ring

private lemma wronskian_imag_eq (U V : ℝ[X]) (hU : U.natDegree ≤ 6) (hV : V.natDegree ≤ 6) :
    (U.map Complex.ofRealHom).eval (2 * Complex.I) *
        (V.map Complex.ofRealHom).eval (-(2 * Complex.I)) -
      (U.map Complex.ofRealHom).eval (-(2 * Complex.I)) *
        (V.map Complex.ofRealHom).eval (2 * Complex.I) =
    2 * Complex.I * ((wImag (fun j => U.coeff j.val) (fun j => V.coeff j.val)) : ℂ) := by
  rw [poly_eval_deg6 U hU, poly_eval_deg6 V hV, poly_eval_deg6 U hU, poly_eval_deg6 V hV]
  unfold wImag pluck
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  push_cast
  apply Complex.ext <;> simp [pow_succ] <;> ring

private lemma norm_sq_p_eq_iff_wronskian (p : ℂ[X]) (z : ℂ) :
    ‖p.eval z‖ ^ 2 = ‖(polyConj p).eval z‖ ^ 2 ↔
      ((rePoly p).map Complex.ofRealHom).eval z *
          ((imPoly p).map Complex.ofRealHom).eval (star z) =
        ((rePoly p).map Complex.ofRealHom).eval (star z) *
          ((imPoly p).map Complex.ofRealHom).eval z := by
  set U := (rePoly p).map Complex.ofRealHom
  set V := (imPoly p).map Complex.ofRealHom
  have hpz : p.eval z = U.eval z + Complex.I * V.eval z := by
    conv_lhs => rw [eq_rePoly_add_I_imPoly p]
    simp [U, V]
  have hcpz : (polyConj p).eval z = U.eval z - Complex.I * V.eval z := by
    conv_lhs => rw [polyConj_eq_rePoly_sub_I_imPoly p]
    simp [U, V]
  have hUs : star (U.eval z) = U.eval (star z) := (map_ofReal_eval_conj (rePoly p) z).symm
  have hVs : star (V.eval z) = V.eval (star z) := (map_ofReal_eval_conj (imPoly p) z).symm
  have h1 : ((‖p.eval z‖ ^ 2 : ℝ) : ℂ) = p.eval z * star (p.eval z) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]
  have h2 : ((‖(polyConj p).eval z‖ ^ 2 : ℝ) : ℂ) =
      (polyConj p).eval z * star ((polyConj p).eval z) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]
  have hdiff : ((‖p.eval z‖ ^ 2 : ℝ) : ℂ) - ((‖(polyConj p).eval z‖ ^ 2 : ℝ) : ℂ) =
      2 * Complex.I * (V.eval z * U.eval (star z) - U.eval z * V.eval (star z)) := by
    rw [h1, h2, hpz, hcpz]
    simp only [star_add, star_sub, star_mul', hUs, hVs]
    have hIs : star Complex.I = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
    rw [hIs]
    ring_nf
  constructor
  · intro heq
    have h0 : ((‖p.eval z‖ ^ 2 : ℝ) : ℂ) - ((‖(polyConj p).eval z‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [heq, sub_self]
    rw [hdiff] at h0
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := by
      intro hc; have := congrArg Complex.im hc; norm_num at this
    have hsub := (mul_eq_zero.mp h0).resolve_left h2I
    linear_combination -hsub
  · intro heq
    have hsub : V.eval z * U.eval (star z) - U.eval z * V.eval (star z) = 0 := by
      linear_combination -heq
    rw [hsub, mul_zero] at hdiff
    have heqC : ((‖p.eval z‖ ^ 2 : ℝ) : ℂ) = ((‖(polyConj p).eval z‖ ^ 2 : ℝ) : ℂ) :=
      sub_eq_zero.mp hdiff
    exact Complex.ofReal_injective heqC

/-- `W_ζ(t) / t ≠ 0` whenever `U, V ∈ ℝ[X]` are `ℂ`-coprime and `ℝ`-independent. -/
private lemma wZetaTilde_ne_zero (U V : ℝ[X]) (hU : U.natDegree ≤ 6) (hV : V.natDegree ≤ 6)
    (hcop : IsCoprime (U.map Complex.ofRealHom) (V.map Complex.ofRealHom))
    (hind : ∀ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) → Polynomial.C α * U + Polynomial.C β * V ≠ 0) :
    wZetaTilde (fun j => U.coeff j.val) (fun j => V.coeff j.val) ≠ 0 := by
  intro hw0
  set Uc : ℂ[X] := U.map Complex.ofRealHom
  set Vc : ℂ[X] := V.map Complex.ofRealHom
  have hUne : U ≠ 0 := fun h => by
    have := hind 1 0 (Or.inl one_ne_zero); simp [h] at this
  have hVne : V ≠ 0 := fun h => by
    have := hind 0 1 (Or.inr one_ne_zero); simp [h] at this
  have hUc_ne : Uc ≠ 0 := by
    intro h; apply hUne; exact Polynomial.map_injective _ Complex.ofReal_injective (by simpa [Uc])
  have hVc_ne : Vc ≠ 0 := by
    intro h; apply hVne; exact Polynomial.map_injective _ Complex.ofReal_injective (by simpa [Vc])
  let Q : ℂ[X] :=
    Uc.comp (Polynomial.C zetaC * Polynomial.X) *
        Vc.comp (Polynomial.C (star zetaC) * Polynomial.X) -
      Uc.comp (Polynomial.C (star zetaC) * Polynomial.X) *
        Vc.comp (Polynomial.C zetaC * Polynomial.X)
  have hQ_real : ∀ t : ℝ, Q.eval (t : ℂ) = 0 := by
    intro t
    have hwr := wronskian_zeta_eq U V hU hV t
    rw [hw0, Polynomial.eval_zero, mul_zero] at hwr
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C,
      Polynomial.eval_X, mul_comm zetaC (t : ℂ), mul_comm (star zetaC) (t : ℂ)]
    simpa [Uc, Vc] using hwr
  let L : List ℂ := (List.range (Q.natDegree + 1)).map (fun n : ℕ => ((n : ℝ) : ℂ))
  have hL_pw : L.Pairwise (· ≠ ·) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp (fun {a b} hab => ?_) (List.nodup_range)
    intro heq
    have hR : (a : ℝ) = (b : ℝ) := Complex.ofReal_injective heq
    exact hab (Nat.cast_injective hR)
  have hQ0 : Q = 0 := eq_zero_of_roots_gt_natDegree Q L hL_pw
    (fun a ha => by
      rw [List.mem_map] at ha; rcases ha with ⟨n, _, rfl⟩; exact hQ_real n)
    (by simp [L])
  have hQeq : Uc.comp (Polynomial.C zetaC * Polynomial.X) *
        Vc.comp (Polynomial.C (star zetaC) * Polynomial.X) =
      Uc.comp (Polynomial.C (star zetaC) * Polynomial.X) *
        Vc.comp (Polynomial.C zetaC * Polynomial.X) := sub_eq_zero.mp hQ0
  have hsz_ne : star zetaC ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [zetaC] at this
  have hcomp := congrArg (fun P => P.comp (Polynomial.C (star zetaC)⁻¹ * Polynomial.X)) hQeq
  rw [Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.comp_assoc, Polynomial.comp_assoc,
    Polynomial.comp_assoc, Polynomial.comp_assoc] at hcomp
  have hc1 : (Polynomial.C zetaC * Polynomial.X).comp (Polynomial.C (star zetaC)⁻¹ * Polynomial.X) =
      Polynomial.C omegaC * Polynomial.X := by
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc,
      ← Polynomial.C_mul, omegaC, div_eq_mul_inv]
  have hc2 : (Polynomial.C (star zetaC) * Polynomial.X).comp
        (Polynomial.C (star zetaC)⁻¹ * Polynomial.X) = Polynomial.X := by
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc,
      ← Polynomial.C_mul, mul_inv_cancel₀ hsz_ne, map_one, one_mul]
  simp only [hc1, hc2, Polynomial.comp_X] at hcomp
  have hdvdU : Uc ∣ Uc.comp (Polynomial.C omegaC * Polynomial.X) :=
    hcop.dvd_of_dvd_mul_right ⟨Vc.comp (Polynomial.C omegaC * Polynomial.X), hcomp⟩
  have hdvdV : Vc ∣ Vc.comp (Polynomial.C omegaC * Polynomial.X) :=
    hcop.symm.dvd_of_dvd_mul_left
      ⟨Uc.comp (Polynomial.C omegaC * Polynomial.X), hcomp.symm.trans (mul_comm _ _)⟩
  have hom_ne : omegaC ≠ 0 := by
    rw [omegaC_eq]; intro h; have := congrArg Complex.re h; norm_num at this
  obtain ⟨rU, hrU⟩ := hdvdU
  obtain ⟨rV, hrV⟩ := hdvdV
  have hrU_ne : rU ≠ 0 := by
    intro h; rw [h, mul_zero] at hrU
    have h0 := congrArg (fun P => P.coeff Uc.natDegree) hrU
    rw [coeff_comp_C_mul_X, Polynomial.coeff_zero] at h0
    exact (mul_ne_zero (pow_ne_zero _ hom_ne) (Polynomial.leadingCoeff_ne_zero.mpr hUc_ne)) h0
  have hrV_ne : rV ≠ 0 := by
    intro h; rw [h, mul_zero] at hrV
    have h0 := congrArg (fun P => P.coeff Vc.natDegree) hrV
    rw [coeff_comp_C_mul_X, Polynomial.coeff_zero] at h0
    exact (mul_ne_zero (pow_ne_zero _ hom_ne) (Polynomial.leadingCoeff_ne_zero.mpr hVc_ne)) h0
  have hrU_deg : rU.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree hrU
    rw [natDegree_comp_C_mul_X Uc hom_ne, Polynomial.natDegree_mul hUc_ne hrU_ne] at hd
    omega
  have hrV_deg : rV.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree hrV
    rw [natDegree_comp_C_mul_X Vc hom_ne, Polynomial.natDegree_mul hVc_ne hrV_ne] at hd
    omega
  set α := rU.coeff 0
  set β := rV.coeff 0
  have hrU_C : rU = Polynomial.C α := Polynomial.eq_C_of_natDegree_eq_zero hrU_deg
  have hrV_C : rV = Polynomial.C β := Polynomial.eq_C_of_natDegree_eq_zero hrV_deg
  rw [hrU_C] at hrU
  rw [hrV_C] at hrV
  rw [hrU, hrV] at hcomp
  have hαβ : α = β := by
    have hUV_ne : Uc * Vc ≠ 0 := mul_ne_zero hUc_ne hVc_ne
    have hmul : Polynomial.C α * (Uc * Vc) = Polynomial.C β * (Uc * Vc) := by
      linear_combination hcomp
    have hCeq : Polynomial.C α = Polynomial.C β := mul_right_cancel₀ hUV_ne hmul
    exact Polynomial.C_injective hCeq
  set d := U.natDegree
  have hUd_ne : U.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hUne
  have hα_val : α = omegaC ^ d := by
    have hc := congrArg (fun P => P.coeff d) hrU
    rw [coeff_comp_C_mul_X, Polynomial.coeff_mul_C] at hc
    have hUcd : Uc.coeff d = (U.coeff d : ℂ) := by simp [Uc]
    rw [hUcd] at hc
    have hneC : (U.coeff d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hUd_ne
    have hmul : α * (U.coeff d : ℂ) = omegaC ^ d * (U.coeff d : ℂ) := by linear_combination -hc
    exact mul_right_cancel₀ hneC hmul
  have hpow_eq_imp : ∀ k : ℕ, omegaC ^ k = omegaC ^ d → k = d := by
    intro k hk
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : omegaC ^ (d - k) = 1 := by
        have hmul : omegaC ^ k * omegaC ^ (d - k) = omegaC ^ k * 1 := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one, hk]
        exact mul_left_cancel₀ (pow_ne_zero k hom_ne) hmul
      exact omegaC_pow_ne_one (by omega) h1
    · have h1 : omegaC ^ (k - d) = 1 := by
        have hmul : omegaC ^ d * omegaC ^ (k - d) = omegaC ^ d * 1 := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt), mul_one, ← hk]
        exact mul_left_cancel₀ (pow_ne_zero d hom_ne) hmul
      exact omegaC_pow_ne_one (by omega) h1
  have hU_mono : U = Polynomial.C (U.coeff d) * Polynomial.X ^ d := by
    ext k
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hkd : k = d
    · subst hkd; simp
    · simp only [hkd, ↓reduceIte, mul_zero]
      by_contra hUk
      have hc := congrArg (fun P => P.coeff k) hrU
      rw [coeff_comp_C_mul_X, Polynomial.coeff_mul_C, hα_val] at hc
      have hUck : Uc.coeff k = (U.coeff k : ℂ) := by simp [Uc]
      rw [hUck] at hc
      have hneC : (U.coeff k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hUk
      exact hkd (hpow_eq_imp k (mul_right_cancel₀ hneC (by linear_combination hc)))
  have hV_mono : V = Polynomial.C (V.coeff d) * Polynomial.X ^ d := by
    ext k
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hkd : k = d
    · subst hkd; simp
    · simp only [hkd, ↓reduceIte, mul_zero]
      by_contra hVk
      have hc := congrArg (fun P => P.coeff k) hrV
      rw [coeff_comp_C_mul_X, Polynomial.coeff_mul_C, ← hαβ, hα_val] at hc
      have hVck : Vc.coeff k = (V.coeff k : ℂ) := by simp [Vc]
      rw [hVck] at hc
      have hneC : (V.coeff k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hVk
      exact hkd (hpow_eq_imp k (mul_right_cancel₀ hneC (by linear_combination hc)))
  have hdep : Polynomial.C (V.coeff d) * U + Polynomial.C (-(U.coeff d)) * V = 0 := by
    set cu := U.coeff d
    set cv := V.coeff d
    have hU' : U = Polynomial.C cu * Polynomial.X ^ d := hU_mono
    have hV' : V = Polynomial.C cv * Polynomial.X ^ d := hV_mono
    rw [hU', hV', Polynomial.C_neg]
    ring
  exact hind (V.coeff d) (-(U.coeff d)) (Or.inr (neg_ne_zero.mpr hUd_ne)) hdep

/-- `GL₂(ℝ)` transformation of `(u, v)` scales all Plücker minors, `wZetaTilde`, and `wImag`
by the determinant `a * d - b * c`. -/
private lemma wZetaTilde_gl2 (u v : Fin 7 → ℝ) (a b c d : ℝ) :
    wZetaTilde (fun j => a * u j + b * v j) (fun j => c * u j + d * v j) =
      Polynomial.C (a * d - b * c) * wZetaTilde u v := by
  ext k
  rw [Polynomial.coeff_C_mul, wZetaTilde_coeff, wZetaTilde_coeff]
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
    simp only [wZetaCoeff, pluck]; ring
  | k + 11 =>
    simp only [wZetaCoeff, mul_zero]

private lemma wImag_gl2 (u v : Fin 7 → ℝ) (a b c d : ℝ) :
    wImag (fun j => a * u j + b * v j) (fun j => c * u j + d * v j) =
      (a * d - b * c) * wImag u v := by
  simp only [wImag, pluck]; ring

private lemma wZetaTilde_natDegree_le_of_deg_le (u v : Fin 7 → ℝ) (m : ℕ)
    (hu : ∀ j : Fin 7, 6 - m < j.val → u j = 0)
    (hv : ∀ j : Fin 7, 6 - m < j.val → v j = 0) :
    (wZetaTilde u v).natDegree ≤ 10 - 2 * m := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [wZetaTilde_coeff]
  have hpl : ∀ j k' : Fin 7, 6 - m < k'.val → pluck u v j k' = 0 := by
    intro j k' hlt; unfold pluck; rw [hu k' hlt, hv k' hlt]; ring
  match k with
  | 0 => omega
  | 1 =>
    have h6 : 6 - m < 2 := by omega
    simp only [wZetaCoeff, hpl 0 2 h6, mul_zero]
  | 2 =>
    have h3 : 6 - m < 3 := by omega
    have h2 : 6 - m < 2 := by omega
    simp only [wZetaCoeff, hpl 0 3 h3, hpl 1 2 h2]; ring
  | 3 =>
    have h4 : 6 - m < 4 := by omega
    have h3 : 6 - m < 3 := by omega
    simp only [wZetaCoeff, hpl 0 4 h4, hpl 1 3 h3]; ring
  | 4 =>
    have h5 : 6 - m < 5 := by omega
    have h4 : 6 - m < 4 := by omega
    have h3 : 6 - m < 3 := by omega
    simp only [wZetaCoeff, hpl 0 5 h5, hpl 1 4 h4, hpl 2 3 h3]; ring
  | 5 =>
    have h6 : 6 - m < 6 := by omega
    have h5 : 6 - m < 5 := by omega
    have h4 : 6 - m < 4 := by omega
    simp only [wZetaCoeff, hpl 0 6 h6, hpl 1 5 h5, hpl 2 4 h4]; ring
  | 6 =>
    have h6 : 6 - m < 6 := by omega
    have h5 : 6 - m < 5 := by omega
    have h4 : 6 - m < 4 := by omega
    simp only [wZetaCoeff, hpl 1 6 h6, hpl 2 5 h5, hpl 3 4 h4]; ring
  | 7 =>
    have h6 : 6 - m < 6 := by omega
    have h5 : 6 - m < 5 := by omega
    simp only [wZetaCoeff, hpl 2 6 h6, hpl 3 5 h5]; ring
  | 8 =>
    have h6 : 6 - m < 6 := by omega
    have h5 : 6 - m < 5 := by omega
    simp only [wZetaCoeff, hpl 3 6 h6, hpl 4 5 h5]; ring
  | 9 =>
    have h6 : 6 - m < 6 := by omega
    simp only [wZetaCoeff, hpl 4 6 h6, mul_zero]
  | 10 =>
    have h6 : 6 - m < 6 := by omega
    simp only [wZetaCoeff, hpl 5 6 h6, mul_zero]
  | k + 11 => rfl

private def mkVec7 (c0 c1 c2 c3 c4 c5 c6 : ℝ) : Fin 7 → ℝ
  | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | 6 => c6

/-! ## Section 5: Exact algebraic bridges to the kernel-checked polynomial certificates -/

/-- The `9` real ray parameters `s ∈ {-6, -5, -4, -3, -2, -1, 1, 2, 4}`. -/
private def rtsList : List ℝ := [-6, -5, -4, -3, -2, -1, 1, 2, 4]

private lemma rtsList_pairwise : rtsList.Pairwise (· ≠ ·) := by
  unfold rtsList; norm_num

private noncomputable def P9 : ℝ[X] := listProdLin rtsList

private lemma P9_eq :
    P9 = Polynomial.C (-5760) + Polynomial.C (-4032) * Polynomial.X +
      Polynomial.C 6664 * Polynomial.X ^ 2 + Polynomial.C 5228 * Polynomial.X ^ 3 +
      Polynomial.C (-714) * Polynomial.X ^ 4 + Polynomial.C (-1239) * Polynomial.X ^ 5 +
      Polynomial.C (-204) * Polynomial.X ^ 6 + Polynomial.C 42 * Polynomial.X ^ 7 +
      Polynomial.C 14 * Polynomial.X ^ 8 + Polynomial.X ^ 9 := by
  simp only [P9, listProdLin, rtsList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    map_neg, map_ofNat, map_one]
  ring

private def rtsDrop0 : List ℝ := [-5, -4, -3, -2, -1, 1, 2, 4]

private lemma rtsDrop0_pairwise : rtsDrop0.Pairwise (· ≠ ·) := by
  unfold rtsDrop0; norm_num

private lemma listProdLin_drop0_eq :
    listProdLin rtsDrop0 =
      Polynomial.C (-960) + Polynomial.C (-512) * Polynomial.X +
      Polynomial.C (1196) * Polynomial.X ^ 2 + Polynomial.C (672) * Polynomial.X ^ 3 +
      Polynomial.C (-231) * Polynomial.X ^ 4 + Polynomial.C (-168) * Polynomial.X ^ 5 +
      Polynomial.C (-6) * Polynomial.X ^ 6 + Polynomial.C (8) * Polynomial.X ^ 7 +
      Polynomial.X ^ 8 := by
  simp only [listProdLin, rtsDrop0, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    map_neg, map_ofNat, map_one]
  ring

private lemma listProdLin_drop0_coeff_zero :
    (listProdLin rtsDrop0).coeff 0 = -960 := by
  rw [listProdLin_drop0_eq]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

private lemma m1_drop0_impossible (u v : Fin 7 → ℝ)
    (hu0 : u 0 = 1) (hu1 : u 1 = 0) (hu6 : u 6 = 0)
    (hv0 : v 0 = 0) (hv1 : v 1 = 1) (hv6 : v 6 = 0)
    (hW : Polynomial.C (-960 : ℝ) * wZetaTilde u v =
      Polynomial.C (-2 : ℝ) * listProdLin rtsDrop0)
    (hI : wImag u v = 0) : False := by
  set a2 := u 2; set a3 := u 3; set a4 := u 4; set a5 := u 5
  set b2 := v 2; set b3 := v 3; set b4 := v 4; set b5 := v 5
  have hc : ∀ k : ℕ, (-960 : ℝ) * wZetaCoeff u v k =
      (-2 : ℝ) * (listProdLin rtsDrop0).coeff k := fun k => by
    have h := congrArg (fun P => P.coeff k) hW
    simpa [Polynomial.coeff_C_mul, wZetaTilde_coeff] using h
  have hW1 := hc 1; have hW2 := hc 2; have hW3 := hc 3
  rw [listProdLin_drop0_eq] at hW1 hW2 hW3
  simp only [wZetaCoeff, pluck, hu0, hu1, hv0, hv1,
    Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_C] at hW1 hW2 hW3
  norm_num at hW1 hW2 hW3
  have hb2 : b2 = 4/15 := by linarith
  have ha2 : a2 = 299/1200 - b3/5 := by linarith
  have ha3 : a3 = 7/100 - 6*b4/5 := by linarith
  have hu_vec : u = mkVec7 1 0 (299/1200 - b3/5) (7/100 - 6*b4/5) a4 a5 0 := by
    funext j; fin_cases j
    · exact hu0
    · exact hu1
    · exact ha2
    · exact ha3
    · rfl
    · rfl
    · exact hu6
  have hv_vec : v = mkVec7 0 1 (4/15) b3 b4 b5 0 := by
    funext j; fin_cases j
    · exact hv0
    · exact hv1
    · exact hb2
    · rfl
    · rfl
    · rfl
    · exact hv6
  let x : Nat → ℝ := fun
    | 0 => a4 | 1 => a5 | 2 => b3 | 3 => b4 | 4 => b5 | _ => 0
  have hx0 : x 0 = a4 := rfl; have hx1 : x 1 = a5 := rfl
  have hx2 : x 2 = b3 := rfl; have hx3 : x 3 = b4 := rfl; have hx4 : x 4 = b5 := rfl
  refine drop0_no_real_sol x ?_ ?_ ?_ ?_ ?_ ?_
  · have h_ev : polyEval 5 x initDrop0_0 =
        (-1/2) * ((-960 : ℝ) * wZetaCoeff u v 4 + 2 * (-231 : ℝ)) := by
      simp only [initDrop0_0, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (-960 : ℝ) * wZetaCoeff u v 4 + 2 * (-231 : ℝ) = 0 := by
      have h := hc 4
      rw [listProdLin_drop0_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop0_1 =
        (-1/16) * ((-960 : ℝ) * wZetaCoeff u v 5 + 2 * (-168 : ℝ)) := by
      simp only [initDrop0_1, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (-960 : ℝ) * wZetaCoeff u v 5 + 2 * (-168 : ℝ) = 0 := by
      have h := hc 5
      rw [listProdLin_drop0_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop0_2 =
        (-1/4) * ((-960 : ℝ) * wZetaCoeff u v 6 + 2 * (-6 : ℝ)) := by
      simp only [initDrop0_2, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (-960 : ℝ) * wZetaCoeff u v 6 + 2 * (-6 : ℝ) = 0 := by
      have h := hc 6
      rw [listProdLin_drop0_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop0_3 =
        (-1/16) * ((-960 : ℝ) * wZetaCoeff u v 7 + 2 * (8 : ℝ)) := by
      simp only [initDrop0_3, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (-960 : ℝ) * wZetaCoeff u v 7 + 2 * (8 : ℝ) = 0 := by
      have h := hc 7
      rw [listProdLin_drop0_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop0_4 =
        (-1/2) * ((-960 : ℝ) * wZetaCoeff u v 8 + 2 * (1 : ℝ)) := by
      simp only [initDrop0_4, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (-960 : ℝ) * wZetaCoeff u v 8 + 2 * (1 : ℝ) = 0 := by
      have h := hc 8
      rw [listProdLin_drop0_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop0_5 = (750) * wImag u v := by
      simp only [initDrop0_5, polyEval, monEval, monEvalAux, wImag, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    rw [h_ev, hI, mul_zero]

private def rtsDrop1 : List ℝ := [-6, -4, -3, -2, -1, 1, 2, 4]

private lemma rtsDrop1_pairwise : rtsDrop1.Pairwise (· ≠ ·) := by
  unfold rtsDrop1; norm_num

private lemma listProdLin_drop1_eq :
    listProdLin rtsDrop1 =
      Polynomial.C (-1152) + Polynomial.C (-576) * Polynomial.X +
      Polynomial.C (1448) * Polynomial.X ^ 2 + Polynomial.C (756) * Polynomial.X ^ 3 +
      Polynomial.C (-294) * Polynomial.X ^ 4 + Polynomial.C (-189) * Polynomial.X ^ 5 +
      Polynomial.C (-3) * Polynomial.X ^ 6 + Polynomial.C (9) * Polynomial.X ^ 7 +
      Polynomial.X ^ 8 := by
  simp only [listProdLin, rtsDrop1, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    map_neg, map_ofNat, map_one]
  ring

private lemma listProdLin_drop1_coeff_zero :
    (listProdLin rtsDrop1).coeff 0 = -1152 := by
  rw [listProdLin_drop1_eq]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

private lemma m1_drop1_impossible (u v : Fin 7 → ℝ)
    (hu0 : u 0 = 1) (hu1 : u 1 = 0) (hu6 : u 6 = 0)
    (hv0 : v 0 = 0) (hv1 : v 1 = 1) (hv6 : v 6 = 0)
    (hW : Polynomial.C (-1152 : ℝ) * wZetaTilde u v =
      Polynomial.C (-2 : ℝ) * listProdLin rtsDrop1)
    (hI : wImag u v = 0) : False := by
  set a2 := u 2; set a3 := u 3; set a4 := u 4; set a5 := u 5
  set b2 := v 2; set b3 := v 3; set b4 := v 4; set b5 := v 5
  have hc : ∀ k : ℕ, (-1152 : ℝ) * wZetaCoeff u v k =
      (-2 : ℝ) * (listProdLin rtsDrop1).coeff k := fun k => by
    have h := congrArg (fun P => P.coeff k) hW
    simpa [Polynomial.coeff_C_mul, wZetaTilde_coeff] using h
  have hW1 := hc 1; have hW2 := hc 2; have hW3 := hc 3
  rw [listProdLin_drop1_eq] at hW1 hW2 hW3
  simp only [wZetaCoeff, pluck, hu0, hu1, hv0, hv1,
    Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_C] at hW1 hW2 hW3
  norm_num at hW1 hW2 hW3
  have hb2 : b2 = 1/4 := by linarith
  have ha2 : a2 = 181/720 - b3/5 := by linarith
  have ha3 : a3 = 21/320 - 6*b4/5 := by linarith
  have hu_vec : u = mkVec7 1 0 (181/720 - b3/5) (21/320 - 6*b4/5) a4 a5 0 := by
    funext j; fin_cases j
    · exact hu0
    · exact hu1
    · exact ha2
    · exact ha3
    · rfl
    · rfl
    · exact hu6
  have hv_vec : v = mkVec7 0 1 (1/4) b3 b4 b5 0 := by
    funext j; fin_cases j
    · exact hv0
    · exact hv1
    · exact hb2
    · rfl
    · rfl
    · rfl
    · exact hv6
  let x : Nat → ℝ := fun
    | 0 => a4 | 1 => a5 | 2 => b3 | 3 => b4 | 4 => b5 | _ => 0
  have hx0 : x 0 = a4 := rfl; have hx1 : x 1 = a5 := rfl
  have hx2 : x 2 = b3 := rfl; have hx3 : x 3 = b4 := rfl; have hx4 : x 4 = b5 := rfl
  refine drop1_no_real_sol x ?_ ?_ ?_ ?_ ?_ ?_
  · have h_ev : polyEval 5 x initDrop1_0 =
        (-1) * ((-1152 : ℝ) * wZetaCoeff u v 4 + 2 * (-294 : ℝ)) := by
      simp only [initDrop1_0, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (-1152 : ℝ) * wZetaCoeff u v 4 + 2 * (-294 : ℝ) = 0 := by
      have h := hc 4
      rw [listProdLin_drop1_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop1_1 =
        (-1/2) * ((-1152 : ℝ) * wZetaCoeff u v 5 + 2 * (-189 : ℝ)) := by
      simp only [initDrop1_1, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (-1152 : ℝ) * wZetaCoeff u v 5 + 2 * (-189 : ℝ) = 0 := by
      have h := hc 5
      rw [listProdLin_drop1_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop1_2 =
        (-1/2) * ((-1152 : ℝ) * wZetaCoeff u v 6 + 2 * (-3 : ℝ)) := by
      simp only [initDrop1_2, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (-1152 : ℝ) * wZetaCoeff u v 6 + 2 * (-3 : ℝ) = 0 := by
      have h := hc 6
      rw [listProdLin_drop1_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop1_3 =
        (-1/18) * ((-1152 : ℝ) * wZetaCoeff u v 7 + 2 * (9 : ℝ)) := by
      simp only [initDrop1_3, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (-1152 : ℝ) * wZetaCoeff u v 7 + 2 * (9 : ℝ) = 0 := by
      have h := hc 7
      rw [listProdLin_drop1_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop1_4 =
        (-1/2) * ((-1152 : ℝ) * wZetaCoeff u v 8 + 2 * (1 : ℝ)) := by
      simp only [initDrop1_4, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (-1152 : ℝ) * wZetaCoeff u v 8 + 2 * (1 : ℝ) = 0 := by
      have h := hc 8
      rw [listProdLin_drop1_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop1_5 = (360) * wImag u v := by
      simp only [initDrop1_5, polyEval, monEval, monEvalAux, wImag, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    rw [h_ev, hI, mul_zero]

private def rtsDrop2 : List ℝ := [-6, -5, -3, -2, -1, 1, 2, 4]

private lemma rtsDrop2_pairwise : rtsDrop2.Pairwise (· ≠ ·) := by
  unfold rtsDrop2; norm_num

private lemma listProdLin_drop2_eq :
    listProdLin rtsDrop2 =
      Polynomial.C (-1440) + Polynomial.C (-648) * Polynomial.X +
      Polynomial.C (1828) * Polynomial.X ^ 2 + Polynomial.C (850) * Polynomial.X ^ 3 +
      Polynomial.C (-391) * Polynomial.X ^ 4 + Polynomial.C (-212) * Polynomial.X ^ 5 +
      Polynomial.C (2) * Polynomial.X ^ 6 + Polynomial.C (10) * Polynomial.X ^ 7 +
      Polynomial.X ^ 8 := by
  simp only [listProdLin, rtsDrop2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    map_neg, map_ofNat, map_one]
  ring

private lemma listProdLin_drop2_coeff_zero :
    (listProdLin rtsDrop2).coeff 0 = -1440 := by
  rw [listProdLin_drop2_eq]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

private lemma m1_drop2_impossible (u v : Fin 7 → ℝ)
    (hu0 : u 0 = 1) (hu1 : u 1 = 0) (hu6 : u 6 = 0)
    (hv0 : v 0 = 0) (hv1 : v 1 = 1) (hv6 : v 6 = 0)
    (hW : Polynomial.C (-1440 : ℝ) * wZetaTilde u v =
      Polynomial.C (-2 : ℝ) * listProdLin rtsDrop2)
    (hI : wImag u v = 0) : False := by
  set a2 := u 2; set a3 := u 3; set a4 := u 4; set a5 := u 5
  set b2 := v 2; set b3 := v 3; set b4 := v 4; set b5 := v 5
  have hc : ∀ k : ℕ, (-1440 : ℝ) * wZetaCoeff u v k =
      (-2 : ℝ) * (listProdLin rtsDrop2).coeff k := fun k => by
    have h := congrArg (fun P => P.coeff k) hW
    simpa [Polynomial.coeff_C_mul, wZetaTilde_coeff] using h
  have hW1 := hc 1; have hW2 := hc 2; have hW3 := hc 3
  rw [listProdLin_drop2_eq] at hW1 hW2 hW3
  simp only [wZetaCoeff, pluck, hu0, hu1, hv0, hv1,
    Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_C] at hW1 hW2 hW3
  norm_num at hW1 hW2 hW3
  have hb2 : b2 = 9/40 := by linarith
  have ha2 : a2 = 457/1800 - b3/5 := by linarith
  have ha3 : a3 = 17/288 - 6*b4/5 := by linarith
  have hu_vec : u = mkVec7 1 0 (457/1800 - b3/5) (17/288 - 6*b4/5) a4 a5 0 := by
    funext j; fin_cases j
    · exact hu0
    · exact hu1
    · exact ha2
    · exact ha3
    · rfl
    · rfl
    · exact hu6
  have hv_vec : v = mkVec7 0 1 (9/40) b3 b4 b5 0 := by
    funext j; fin_cases j
    · exact hv0
    · exact hv1
    · exact hb2
    · rfl
    · rfl
    · rfl
    · exact hv6
  let x : Nat → ℝ := fun
    | 0 => a4 | 1 => a5 | 2 => b3 | 3 => b4 | 4 => b5 | _ => 0
  have hx0 : x 0 = a4 := rfl; have hx1 : x 1 = a5 := rfl
  have hx2 : x 2 = b3 := rfl; have hx3 : x 3 = b4 := rfl; have hx4 : x 4 = b5 := rfl
  refine drop2_no_real_sol x ?_ ?_ ?_ ?_ ?_ ?_
  · have h_ev : polyEval 5 x initDrop2_0 =
        (-4) * ((-1440 : ℝ) * wZetaCoeff u v 4 + 2 * (-391 : ℝ)) := by
      simp only [initDrop2_0, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (-1440 : ℝ) * wZetaCoeff u v 4 + 2 * (-391 : ℝ) = 0 := by
      have h := hc 4
      rw [listProdLin_drop2_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop2_1 =
        (-1/8) * ((-1440 : ℝ) * wZetaCoeff u v 5 + 2 * (-212 : ℝ)) := by
      simp only [initDrop2_1, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (-1440 : ℝ) * wZetaCoeff u v 5 + 2 * (-212 : ℝ) = 0 := by
      have h := hc 5
      rw [listProdLin_drop2_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop2_2 =
        (-1/2) * ((-1440 : ℝ) * wZetaCoeff u v 6 + 2 * (2 : ℝ)) := by
      simp only [initDrop2_2, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (-1440 : ℝ) * wZetaCoeff u v 6 + 2 * (2 : ℝ) = 0 := by
      have h := hc 6
      rw [listProdLin_drop2_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop2_3 =
        (-1/20) * ((-1440 : ℝ) * wZetaCoeff u v 7 + 2 * (10 : ℝ)) := by
      simp only [initDrop2_3, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (-1440 : ℝ) * wZetaCoeff u v 7 + 2 * (10 : ℝ) = 0 := by
      have h := hc 7
      rw [listProdLin_drop2_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop2_4 =
        (-1/2) * ((-1440 : ℝ) * wZetaCoeff u v 8 + 2 * (1 : ℝ)) := by
      simp only [initDrop2_4, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (-1440 : ℝ) * wZetaCoeff u v 8 + 2 * (1 : ℝ) = 0 := by
      have h := hc 8
      rw [listProdLin_drop2_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop2_5 = (1800) * wImag u v := by
      simp only [initDrop2_5, polyEval, monEval, monEvalAux, wImag, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    rw [h_ev, hI, mul_zero]

private def rtsDrop3 : List ℝ := [-6, -5, -4, -2, -1, 1, 2, 4]

private lemma rtsDrop3_pairwise : rtsDrop3.Pairwise (· ≠ ·) := by
  unfold rtsDrop3; norm_num

private lemma listProdLin_drop3_eq :
    listProdLin rtsDrop3 =
      Polynomial.C (-1920) + Polynomial.C (-704) * Polynomial.X +
      Polynomial.C (2456) * Polynomial.X ^ 2 + Polynomial.C (924) * Polynomial.X ^ 3 +
      Polynomial.C (-546) * Polynomial.X ^ 4 + Polynomial.C (-231) * Polynomial.X ^ 5 +
      Polynomial.C (9) * Polynomial.X ^ 6 + Polynomial.C (11) * Polynomial.X ^ 7 +
      Polynomial.X ^ 8 := by
  simp only [listProdLin, rtsDrop3, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    map_neg, map_ofNat, map_one]
  ring

private lemma listProdLin_drop3_coeff_zero :
    (listProdLin rtsDrop3).coeff 0 = -1920 := by
  rw [listProdLin_drop3_eq]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

private lemma m1_drop3_impossible (u v : Fin 7 → ℝ)
    (hu0 : u 0 = 1) (hu1 : u 1 = 0) (hu6 : u 6 = 0)
    (hv0 : v 0 = 0) (hv1 : v 1 = 1) (hv6 : v 6 = 0)
    (hW : Polynomial.C (-1920 : ℝ) * wZetaTilde u v =
      Polynomial.C (-2 : ℝ) * listProdLin rtsDrop3)
    (hI : wImag u v = 0) : False := by
  set a2 := u 2; set a3 := u 3; set a4 := u 4; set a5 := u 5
  set b2 := v 2; set b3 := v 3; set b4 := v 4; set b5 := v 5
  have hc : ∀ k : ℕ, (-1920 : ℝ) * wZetaCoeff u v k =
      (-2 : ℝ) * (listProdLin rtsDrop3).coeff k := fun k => by
    have h := congrArg (fun P => P.coeff k) hW
    simpa [Polynomial.coeff_C_mul, wZetaTilde_coeff] using h
  have hW1 := hc 1; have hW2 := hc 2; have hW3 := hc 3
  rw [listProdLin_drop3_eq] at hW1 hW2 hW3
  simp only [wZetaCoeff, pluck, hu0, hu1, hv0, hv1,
    Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_C] at hW1 hW2 hW3
  norm_num at hW1 hW2 hW3
  have hb2 : b2 = 11/60 := by linarith
  have ha2 : a2 = 307/1200 - b3/5 := by linarith
  have ha3 : a3 = 77/1600 - 6*b4/5 := by linarith
  have hu_vec : u = mkVec7 1 0 (307/1200 - b3/5) (77/1600 - 6*b4/5) a4 a5 0 := by
    funext j; fin_cases j
    · exact hu0
    · exact hu1
    · exact ha2
    · exact ha3
    · rfl
    · rfl
    · exact hu6
  have hv_vec : v = mkVec7 0 1 (11/60) b3 b4 b5 0 := by
    funext j; fin_cases j
    · exact hv0
    · exact hv1
    · exact hb2
    · rfl
    · rfl
    · rfl
    · exact hv6
  let x : Nat → ℝ := fun
    | 0 => a4 | 1 => a5 | 2 => b3 | 3 => b4 | 4 => b5 | _ => 0
  have hx0 : x 0 = a4 := rfl; have hx1 : x 1 = a5 := rfl
  have hx2 : x 2 = b3 := rfl; have hx3 : x 3 = b4 := rfl; have hx4 : x 4 = b5 := rfl
  refine drop3_no_real_sol x ?_ ?_ ?_ ?_ ?_ ?_
  · have h_ev : polyEval 5 x initDrop3_0 =
        (-1) * ((-1920 : ℝ) * wZetaCoeff u v 4 + 2 * (-546 : ℝ)) := by
      simp only [initDrop3_0, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (-1920 : ℝ) * wZetaCoeff u v 4 + 2 * (-546 : ℝ) = 0 := by
      have h := hc 4
      rw [listProdLin_drop3_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop3_1 =
        (-1/2) * ((-1920 : ℝ) * wZetaCoeff u v 5 + 2 * (-231 : ℝ)) := by
      simp only [initDrop3_1, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (-1920 : ℝ) * wZetaCoeff u v 5 + 2 * (-231 : ℝ) = 0 := by
      have h := hc 5
      rw [listProdLin_drop3_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop3_2 =
        (-1/2) * ((-1920 : ℝ) * wZetaCoeff u v 6 + 2 * (9 : ℝ)) := by
      simp only [initDrop3_2, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (-1920 : ℝ) * wZetaCoeff u v 6 + 2 * (9 : ℝ) = 0 := by
      have h := hc 6
      rw [listProdLin_drop3_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop3_3 =
        (-1/2) * ((-1920 : ℝ) * wZetaCoeff u v 7 + 2 * (11 : ℝ)) := by
      simp only [initDrop3_3, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (-1920 : ℝ) * wZetaCoeff u v 7 + 2 * (11 : ℝ) = 0 := by
      have h := hc 7
      rw [listProdLin_drop3_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop3_4 =
        (-1/2) * ((-1920 : ℝ) * wZetaCoeff u v 8 + 2 * (1 : ℝ)) := by
      simp only [initDrop3_4, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (-1920 : ℝ) * wZetaCoeff u v 8 + 2 * (1 : ℝ) = 0 := by
      have h := hc 8
      rw [listProdLin_drop3_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop3_5 = (3000) * wImag u v := by
      simp only [initDrop3_5, polyEval, monEval, monEvalAux, wImag, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    rw [h_ev, hI, mul_zero]

private def rtsDrop4 : List ℝ := [-6, -5, -4, -3, -1, 1, 2, 4]

private lemma rtsDrop4_pairwise : rtsDrop4.Pairwise (· ≠ ·) := by
  unfold rtsDrop4; norm_num

private lemma listProdLin_drop4_eq :
    listProdLin rtsDrop4 =
      Polynomial.C (-2880) + Polynomial.C (-576) * Polynomial.X +
      Polynomial.C (3620) * Polynomial.X ^ 2 + Polynomial.C (804) * Polynomial.X ^ 3 +
      Polynomial.C (-759) * Polynomial.X ^ 4 + Polynomial.C (-240) * Polynomial.X ^ 5 +
      Polynomial.C (18) * Polynomial.X ^ 6 + Polynomial.C (12) * Polynomial.X ^ 7 +
      Polynomial.X ^ 8 := by
  simp only [listProdLin, rtsDrop4, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    map_neg, map_ofNat, map_one]
  ring

private lemma listProdLin_drop4_coeff_zero :
    (listProdLin rtsDrop4).coeff 0 = -2880 := by
  rw [listProdLin_drop4_eq]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

private lemma m1_drop4_impossible (u v : Fin 7 → ℝ)
    (hu0 : u 0 = 1) (hu1 : u 1 = 0) (hu6 : u 6 = 0)
    (hv0 : v 0 = 0) (hv1 : v 1 = 1) (hv6 : v 6 = 0)
    (hW : Polynomial.C (-2880 : ℝ) * wZetaTilde u v =
      Polynomial.C (-2 : ℝ) * listProdLin rtsDrop4)
    (hI : wImag u v = 0) : False := by
  set a2 := u 2; set a3 := u 3; set a4 := u 4; set a5 := u 5
  set b2 := v 2; set b3 := v 3; set b4 := v 4; set b5 := v 5
  have hc : ∀ k : ℕ, (-2880 : ℝ) * wZetaCoeff u v k =
      (-2 : ℝ) * (listProdLin rtsDrop4).coeff k := fun k => by
    have h := congrArg (fun P => P.coeff k) hW
    simpa [Polynomial.coeff_C_mul, wZetaTilde_coeff] using h
  have hW1 := hc 1; have hW2 := hc 2; have hW3 := hc 3
  rw [listProdLin_drop4_eq] at hW1 hW2 hW3
  simp only [wZetaCoeff, pluck, hu0, hu1, hv0, hv1,
    Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_C] at hW1 hW2 hW3
  norm_num at hW1 hW2 hW3
  have hb2 : b2 = 1/10 := by linarith
  have ha2 : a2 = 181/720 - b3/5 := by linarith
  have ha3 : a3 = 67/2400 - 6*b4/5 := by linarith
  have hu_vec : u = mkVec7 1 0 (181/720 - b3/5) (67/2400 - 6*b4/5) a4 a5 0 := by
    funext j; fin_cases j
    · exact hu0
    · exact hu1
    · exact ha2
    · exact ha3
    · rfl
    · rfl
    · exact hu6
  have hv_vec : v = mkVec7 0 1 (1/10) b3 b4 b5 0 := by
    funext j; fin_cases j
    · exact hv0
    · exact hv1
    · exact hb2
    · rfl
    · rfl
    · rfl
    · exact hv6
  let x : Nat → ℝ := fun
    | 0 => a4 | 1 => a5 | 2 => b3 | 3 => b4 | 4 => b5 | _ => 0
  have hx0 : x 0 = a4 := rfl; have hx1 : x 1 = a5 := rfl
  have hx2 : x 2 = b3 := rfl; have hx3 : x 3 = b4 := rfl; have hx4 : x 4 = b5 := rfl
  refine drop4_no_real_sol x ?_ ?_ ?_ ?_ ?_ ?_
  · have h_ev : polyEval 5 x initDrop4_0 =
        (-1/40) * ((-2880 : ℝ) * wZetaCoeff u v 4 + 2 * (-759 : ℝ)) := by
      simp only [initDrop4_0, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (-2880 : ℝ) * wZetaCoeff u v 4 + 2 * (-759 : ℝ) = 0 := by
      have h := hc 4
      rw [listProdLin_drop4_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop4_1 =
        (-1/80) * ((-2880 : ℝ) * wZetaCoeff u v 5 + 2 * (-240 : ℝ)) := by
      simp only [initDrop4_1, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (-2880 : ℝ) * wZetaCoeff u v 5 + 2 * (-240 : ℝ) = 0 := by
      have h := hc 5
      rw [listProdLin_drop4_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop4_2 =
        (-1/4) * ((-2880 : ℝ) * wZetaCoeff u v 6 + 2 * (18 : ℝ)) := by
      simp only [initDrop4_2, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (-2880 : ℝ) * wZetaCoeff u v 6 + 2 * (18 : ℝ) = 0 := by
      have h := hc 6
      rw [listProdLin_drop4_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop4_3 =
        (-1/24) * ((-2880 : ℝ) * wZetaCoeff u v 7 + 2 * (12 : ℝ)) := by
      simp only [initDrop4_3, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (-2880 : ℝ) * wZetaCoeff u v 7 + 2 * (12 : ℝ) = 0 := by
      have h := hc 7
      rw [listProdLin_drop4_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop4_4 =
        (-1/2) * ((-2880 : ℝ) * wZetaCoeff u v 8 + 2 * (1 : ℝ)) := by
      simp only [initDrop4_4, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (-2880 : ℝ) * wZetaCoeff u v 8 + 2 * (1 : ℝ) = 0 := by
      have h := hc 8
      rw [listProdLin_drop4_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop4_5 = (1125) * wImag u v := by
      simp only [initDrop4_5, polyEval, monEval, monEvalAux, wImag, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    rw [h_ev, hI, mul_zero]

private def rtsDrop5 : List ℝ := [-6, -5, -4, -3, -2, 1, 2, 4]

private lemma rtsDrop5_pairwise : rtsDrop5.Pairwise (· ≠ ·) := by
  unfold rtsDrop5; norm_num

private lemma listProdLin_drop5_eq :
    listProdLin rtsDrop5 =
      Polynomial.C (-5760) + Polynomial.C (1728) * Polynomial.X +
      Polynomial.C (4936) * Polynomial.X ^ 2 + Polynomial.C (292) * Polynomial.X ^ 3 +
      Polynomial.C (-1006) * Polynomial.X ^ 4 + Polynomial.C (-233) * Polynomial.X ^ 5 +
      Polynomial.C (29) * Polynomial.X ^ 6 + Polynomial.C (13) * Polynomial.X ^ 7 +
      Polynomial.X ^ 8 := by
  simp only [listProdLin, rtsDrop5, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    map_neg, map_ofNat, map_one]
  ring

private lemma listProdLin_drop5_coeff_zero :
    (listProdLin rtsDrop5).coeff 0 = -5760 := by
  rw [listProdLin_drop5_eq]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

private lemma m1_drop5_impossible (u v : Fin 7 → ℝ)
    (hu0 : u 0 = 1) (hu1 : u 1 = 0) (hu6 : u 6 = 0)
    (hv0 : v 0 = 0) (hv1 : v 1 = 1) (hv6 : v 6 = 0)
    (hW : Polynomial.C (-5760 : ℝ) * wZetaTilde u v =
      Polynomial.C (-2 : ℝ) * listProdLin rtsDrop5)
    (hI : wImag u v = 0) : False := by
  set a2 := u 2; set a3 := u 3; set a4 := u 4; set a5 := u 5
  set b2 := v 2; set b3 := v 3; set b4 := v 4; set b5 := v 5
  have hc : ∀ k : ℕ, (-5760 : ℝ) * wZetaCoeff u v k =
      (-2 : ℝ) * (listProdLin rtsDrop5).coeff k := fun k => by
    have h := congrArg (fun P => P.coeff k) hW
    simpa [Polynomial.coeff_C_mul, wZetaTilde_coeff] using h
  have hW1 := hc 1; have hW2 := hc 2; have hW3 := hc 3
  rw [listProdLin_drop5_eq] at hW1 hW2 hW3
  simp only [wZetaCoeff, pluck, hu0, hu1, hv0, hv1,
    Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_C] at hW1 hW2 hW3
  norm_num at hW1 hW2 hW3
  have hb2 : b2 = -3/20 := by linarith
  have ha2 : a2 = 617/3600 - b3/5 := by linarith
  have ha3 : a3 = 73/14400 - 6*b4/5 := by linarith
  have hu_vec : u = mkVec7 1 0 (617/3600 - b3/5) (73/14400 - 6*b4/5) a4 a5 0 := by
    funext j; fin_cases j
    · exact hu0
    · exact hu1
    · exact ha2
    · exact ha3
    · rfl
    · rfl
    · exact hu6
  have hv_vec : v = mkVec7 0 1 (-3/20) b3 b4 b5 0 := by
    funext j; fin_cases j
    · exact hv0
    · exact hv1
    · exact hb2
    · rfl
    · rfl
    · rfl
    · exact hv6
  let x : Nat → ℝ := fun
    | 0 => a4 | 1 => a5 | 2 => b3 | 3 => b4 | 4 => b5 | _ => 0
  have hx0 : x 0 = a4 := rfl; have hx1 : x 1 = a5 := rfl
  have hx2 : x 2 = b3 := rfl; have hx3 : x 3 = b4 := rfl; have hx4 : x 4 = b5 := rfl
  refine drop5_no_real_sol x ?_ ?_ ?_ ?_ ?_ ?_
  · have h_ev : polyEval 5 x initDrop5_0 =
        (-1) * ((-5760 : ℝ) * wZetaCoeff u v 4 + 2 * (-1006 : ℝ)) := by
      simp only [initDrop5_0, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (-5760 : ℝ) * wZetaCoeff u v 4 + 2 * (-1006 : ℝ) = 0 := by
      have h := hc 4
      rw [listProdLin_drop5_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop5_1 =
        (-1/2) * ((-5760 : ℝ) * wZetaCoeff u v 5 + 2 * (-233 : ℝ)) := by
      simp only [initDrop5_1, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (-5760 : ℝ) * wZetaCoeff u v 5 + 2 * (-233 : ℝ) = 0 := by
      have h := hc 5
      rw [listProdLin_drop5_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop5_2 =
        (-1/2) * ((-5760 : ℝ) * wZetaCoeff u v 6 + 2 * (29 : ℝ)) := by
      simp only [initDrop5_2, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (-5760 : ℝ) * wZetaCoeff u v 6 + 2 * (29 : ℝ) = 0 := by
      have h := hc 6
      rw [listProdLin_drop5_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop5_3 =
        (-1/2) * ((-5760 : ℝ) * wZetaCoeff u v 7 + 2 * (13 : ℝ)) := by
      simp only [initDrop5_3, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (-5760 : ℝ) * wZetaCoeff u v 7 + 2 * (13 : ℝ) = 0 := by
      have h := hc 7
      rw [listProdLin_drop5_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop5_4 =
        (-1/2) * ((-5760 : ℝ) * wZetaCoeff u v 8 + 2 * (1 : ℝ)) := by
      simp only [initDrop5_4, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (-5760 : ℝ) * wZetaCoeff u v 8 + 2 * (1 : ℝ) = 0 := by
      have h := hc 8
      rw [listProdLin_drop5_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop5_5 = (9000) * wImag u v := by
      simp only [initDrop5_5, polyEval, monEval, monEvalAux, wImag, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    rw [h_ev, hI, mul_zero]

private def rtsDrop6 : List ℝ := [-6, -5, -4, -3, -2, -1, 2, 4]

private lemma rtsDrop6_pairwise : rtsDrop6.Pairwise (· ≠ ·) := by
  unfold rtsDrop6; norm_num

private lemma listProdLin_drop6_eq :
    listProdLin rtsDrop6 =
      Polynomial.C (5760) + Polynomial.C (9792) * Polynomial.X +
      Polynomial.C (3128) * Polynomial.X ^ 2 + Polynomial.C (-2100) * Polynomial.X ^ 3 +
      Polynomial.C (-1386) * Polynomial.X ^ 4 + Polynomial.C (-147) * Polynomial.X ^ 5 +
      Polynomial.C (57) * Polynomial.X ^ 6 + Polynomial.C (15) * Polynomial.X ^ 7 +
      Polynomial.X ^ 8 := by
  simp only [listProdLin, rtsDrop6, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    map_neg, map_ofNat, map_one]
  ring

private lemma listProdLin_drop6_coeff_zero :
    (listProdLin rtsDrop6).coeff 0 = 5760 := by
  rw [listProdLin_drop6_eq]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

private lemma m1_drop6_impossible (u v : Fin 7 → ℝ)
    (hu0 : u 0 = 1) (hu1 : u 1 = 0) (hu6 : u 6 = 0)
    (hv0 : v 0 = 0) (hv1 : v 1 = 1) (hv6 : v 6 = 0)
    (hW : Polynomial.C (5760 : ℝ) * wZetaTilde u v =
      Polynomial.C (-2 : ℝ) * listProdLin rtsDrop6)
    (hI : wImag u v = 0) : False := by
  set a2 := u 2; set a3 := u 3; set a4 := u 4; set a5 := u 5
  set b2 := v 2; set b3 := v 3; set b4 := v 4; set b5 := v 5
  have hc : ∀ k : ℕ, (5760 : ℝ) * wZetaCoeff u v k =
      (-2 : ℝ) * (listProdLin rtsDrop6).coeff k := fun k => by
    have h := congrArg (fun P => P.coeff k) hW
    simpa [Polynomial.coeff_C_mul, wZetaTilde_coeff] using h
  have hW1 := hc 1; have hW2 := hc 2; have hW3 := hc 3
  rw [listProdLin_drop6_eq] at hW1 hW2 hW3
  simp only [wZetaCoeff, pluck, hu0, hu1, hv0, hv1,
    Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_C] at hW1 hW2 hW3
  norm_num at hW1 hW2 hW3
  have hb2 : b2 = 17/20 := by linarith
  have ha2 : a2 = -b3/5 - 391/3600 := by linarith
  have ha3 : a3 = 7/192 - 6*b4/5 := by linarith
  have hu_vec : u = mkVec7 1 0 (-b3/5 - 391/3600) (7/192 - 6*b4/5) a4 a5 0 := by
    funext j; fin_cases j
    · exact hu0
    · exact hu1
    · exact ha2
    · exact ha3
    · rfl
    · rfl
    · exact hu6
  have hv_vec : v = mkVec7 0 1 (17/20) b3 b4 b5 0 := by
    funext j; fin_cases j
    · exact hv0
    · exact hv1
    · exact hb2
    · rfl
    · rfl
    · rfl
    · exact hv6
  let x : Nat → ℝ := fun
    | 0 => a4 | 1 => a5 | 2 => b3 | 3 => b4 | 4 => b5 | _ => 0
  have hx0 : x 0 = a4 := rfl; have hx1 : x 1 = a5 := rfl
  have hx2 : x 2 = b3 := rfl; have hx3 : x 3 = b4 := rfl; have hx4 : x 4 = b5 := rfl
  refine drop6_no_real_sol x ?_ ?_ ?_ ?_ ?_ ?_
  · have h_ev : polyEval 5 x initDrop6_0 =
        (1) * ((5760 : ℝ) * wZetaCoeff u v 4 + 2 * (-1386 : ℝ)) := by
      simp only [initDrop6_0, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (5760 : ℝ) * wZetaCoeff u v 4 + 2 * (-1386 : ℝ) = 0 := by
      have h := hc 4
      rw [listProdLin_drop6_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop6_1 =
        (1/2) * ((5760 : ℝ) * wZetaCoeff u v 5 + 2 * (-147 : ℝ)) := by
      simp only [initDrop6_1, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (5760 : ℝ) * wZetaCoeff u v 5 + 2 * (-147 : ℝ) = 0 := by
      have h := hc 5
      rw [listProdLin_drop6_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop6_2 =
        (1/2) * ((5760 : ℝ) * wZetaCoeff u v 6 + 2 * (57 : ℝ)) := by
      simp only [initDrop6_2, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (5760 : ℝ) * wZetaCoeff u v 6 + 2 * (57 : ℝ) = 0 := by
      have h := hc 6
      rw [listProdLin_drop6_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop6_3 =
        (1/30) * ((5760 : ℝ) * wZetaCoeff u v 7 + 2 * (15 : ℝ)) := by
      simp only [initDrop6_3, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (5760 : ℝ) * wZetaCoeff u v 7 + 2 * (15 : ℝ) = 0 := by
      have h := hc 7
      rw [listProdLin_drop6_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop6_4 =
        (1/2) * ((5760 : ℝ) * wZetaCoeff u v 8 + 2 * (1 : ℝ)) := by
      simp only [initDrop6_4, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (5760 : ℝ) * wZetaCoeff u v 8 + 2 * (1 : ℝ) = 0 := by
      have h := hc 8
      rw [listProdLin_drop6_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop6_5 = (1800) * wImag u v := by
      simp only [initDrop6_5, polyEval, monEval, monEvalAux, wImag, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    rw [h_ev, hI, mul_zero]

private def rtsDrop7 : List ℝ := [-6, -5, -4, -3, -2, -1, 1, 4]

private lemma rtsDrop7_pairwise : rtsDrop7.Pairwise (· ≠ ·) := by
  unfold rtsDrop7; norm_num

private lemma listProdLin_drop7_eq :
    listProdLin rtsDrop7 =
      Polynomial.C (2880) + Polynomial.C (3456) * Polynomial.X +
      Polynomial.C (-1604) * Polynomial.X ^ 2 + Polynomial.C (-3416) * Polynomial.X ^ 3 +
      Polynomial.C (-1351) * Polynomial.X ^ 4 + Polynomial.C (-56) * Polynomial.X ^ 5 +
      Polynomial.C (74) * Polynomial.X ^ 6 + Polynomial.C (16) * Polynomial.X ^ 7 +
      Polynomial.X ^ 8 := by
  simp only [listProdLin, rtsDrop7, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    map_neg, map_ofNat, map_one]
  ring

private lemma listProdLin_drop7_coeff_zero :
    (listProdLin rtsDrop7).coeff 0 = 2880 := by
  rw [listProdLin_drop7_eq]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

private lemma m1_drop7_impossible (u v : Fin 7 → ℝ)
    (hu0 : u 0 = 1) (hu1 : u 1 = 0) (hu6 : u 6 = 0)
    (hv0 : v 0 = 0) (hv1 : v 1 = 1) (hv6 : v 6 = 0)
    (hW : Polynomial.C (2880 : ℝ) * wZetaTilde u v =
      Polynomial.C (-2 : ℝ) * listProdLin rtsDrop7)
    (hI : wImag u v = 0) : False := by
  set a2 := u 2; set a3 := u 3; set a4 := u 4; set a5 := u 5
  set b2 := v 2; set b3 := v 3; set b4 := v 4; set b5 := v 5
  have hc : ∀ k : ℕ, (2880 : ℝ) * wZetaCoeff u v k =
      (-2 : ℝ) * (listProdLin rtsDrop7).coeff k := fun k => by
    have h := congrArg (fun P => P.coeff k) hW
    simpa [Polynomial.coeff_C_mul, wZetaTilde_coeff] using h
  have hW1 := hc 1; have hW2 := hc 2; have hW3 := hc 3
  rw [listProdLin_drop7_eq] at hW1 hW2 hW3
  simp only [wZetaCoeff, pluck, hu0, hu1, hv0, hv1,
    Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_C] at hW1 hW2 hW3
  norm_num at hW1 hW2 hW3
  have hb2 : b2 = 3/5 := by linarith
  have ha2 : a2 = 401/3600 - b3/5 := by linarith
  have ha3 : a3 = 427/3600 - 6*b4/5 := by linarith
  have hu_vec : u = mkVec7 1 0 (401/3600 - b3/5) (427/3600 - 6*b4/5) a4 a5 0 := by
    funext j; fin_cases j
    · exact hu0
    · exact hu1
    · exact ha2
    · exact ha3
    · rfl
    · rfl
    · exact hu6
  have hv_vec : v = mkVec7 0 1 (3/5) b3 b4 b5 0 := by
    funext j; fin_cases j
    · exact hv0
    · exact hv1
    · exact hb2
    · rfl
    · rfl
    · rfl
    · exact hv6
  let x : Nat → ℝ := fun
    | 0 => a4 | 1 => a5 | 2 => b3 | 3 => b4 | 4 => b5 | _ => 0
  have hx0 : x 0 = a4 := rfl; have hx1 : x 1 = a5 := rfl
  have hx2 : x 2 = b3 := rfl; have hx3 : x 3 = b4 := rfl; have hx4 : x 4 = b5 := rfl
  refine drop7_no_real_sol x ?_ ?_ ?_ ?_ ?_ ?_
  · have h_ev : polyEval 5 x initDrop7_0 =
        (1/2) * ((2880 : ℝ) * wZetaCoeff u v 4 + 2 * (-1351 : ℝ)) := by
      simp only [initDrop7_0, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (2880 : ℝ) * wZetaCoeff u v 4 + 2 * (-1351 : ℝ) = 0 := by
      have h := hc 4
      rw [listProdLin_drop7_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop7_1 =
        (1/16) * ((2880 : ℝ) * wZetaCoeff u v 5 + 2 * (-56 : ℝ)) := by
      simp only [initDrop7_1, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (2880 : ℝ) * wZetaCoeff u v 5 + 2 * (-56 : ℝ) = 0 := by
      have h := hc 5
      rw [listProdLin_drop7_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop7_2 =
        (1/4) * ((2880 : ℝ) * wZetaCoeff u v 6 + 2 * (74 : ℝ)) := by
      simp only [initDrop7_2, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (2880 : ℝ) * wZetaCoeff u v 6 + 2 * (74 : ℝ) = 0 := by
      have h := hc 6
      rw [listProdLin_drop7_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop7_3 =
        (1/16) * ((2880 : ℝ) * wZetaCoeff u v 7 + 2 * (16 : ℝ)) := by
      simp only [initDrop7_3, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (2880 : ℝ) * wZetaCoeff u v 7 + 2 * (16 : ℝ) = 0 := by
      have h := hc 7
      rw [listProdLin_drop7_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop7_4 =
        (1/2) * ((2880 : ℝ) * wZetaCoeff u v 8 + 2 * (1 : ℝ)) := by
      simp only [initDrop7_4, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (2880 : ℝ) * wZetaCoeff u v 8 + 2 * (1 : ℝ) = 0 := by
      have h := hc 8
      rw [listProdLin_drop7_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop7_5 = (2250) * wImag u v := by
      simp only [initDrop7_5, polyEval, monEval, monEvalAux, wImag, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    rw [h_ev, hI, mul_zero]

private def rtsDrop8 : List ℝ := [-6, -5, -4, -3, -2, -1, 1, 2]

private lemma rtsDrop8_pairwise : rtsDrop8.Pairwise (· ≠ ·) := by
  unfold rtsDrop8; norm_num

private lemma listProdLin_drop8_eq :
    listProdLin rtsDrop8 =
      Polynomial.C (1440) + Polynomial.C (1368) * Polynomial.X +
      Polynomial.C (-1324) * Polynomial.X ^ 2 + Polynomial.C (-1638) * Polynomial.X ^ 3 +
      Polynomial.C (-231) * Polynomial.X ^ 4 + Polynomial.C (252) * Polynomial.X ^ 5 +
      Polynomial.C (114) * Polynomial.X ^ 6 + Polynomial.C (18) * Polynomial.X ^ 7 +
      Polynomial.X ^ 8 := by
  simp only [listProdLin, rtsDrop8, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    map_neg, map_ofNat, map_one]
  ring

private lemma listProdLin_drop8_coeff_zero :
    (listProdLin rtsDrop8).coeff 0 = 1440 := by
  rw [listProdLin_drop8_eq]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

private lemma m1_drop8_impossible (u v : Fin 7 → ℝ)
    (hu0 : u 0 = 1) (hu1 : u 1 = 0) (hu6 : u 6 = 0)
    (hv0 : v 0 = 0) (hv1 : v 1 = 1) (hv6 : v 6 = 0)
    (hW : Polynomial.C (1440 : ℝ) * wZetaTilde u v =
      Polynomial.C (-2 : ℝ) * listProdLin rtsDrop8)
    (hI : wImag u v = 0) : False := by
  set a2 := u 2; set a3 := u 3; set a4 := u 4; set a5 := u 5
  set b2 := v 2; set b3 := v 3; set b4 := v 4; set b5 := v 5
  have hc : ∀ k : ℕ, (1440 : ℝ) * wZetaCoeff u v k =
      (-2 : ℝ) * (listProdLin rtsDrop8).coeff k := fun k => by
    have h := congrArg (fun P => P.coeff k) hW
    simpa [Polynomial.coeff_C_mul, wZetaTilde_coeff] using h
  have hW1 := hc 1; have hW2 := hc 2; have hW3 := hc 3
  rw [listProdLin_drop8_eq] at hW1 hW2 hW3
  simp only [wZetaCoeff, pluck, hu0, hu1, hv0, hv1,
    Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_C] at hW1 hW2 hW3
  norm_num at hW1 hW2 hW3
  have hb2 : b2 = 19/40 := by linarith
  have ha2 : a2 = 331/1800 - b3/5 := by linarith
  have ha3 : a3 = 91/800 - 6*b4/5 := by linarith
  have hu_vec : u = mkVec7 1 0 (331/1800 - b3/5) (91/800 - 6*b4/5) a4 a5 0 := by
    funext j; fin_cases j
    · exact hu0
    · exact hu1
    · exact ha2
    · exact ha3
    · rfl
    · rfl
    · exact hu6
  have hv_vec : v = mkVec7 0 1 (19/40) b3 b4 b5 0 := by
    funext j; fin_cases j
    · exact hv0
    · exact hv1
    · exact hb2
    · rfl
    · rfl
    · rfl
    · exact hv6
  let x : Nat → ℝ := fun
    | 0 => a4 | 1 => a5 | 2 => b3 | 3 => b4 | 4 => b5 | _ => 0
  have hx0 : x 0 = a4 := rfl; have hx1 : x 1 = a5 := rfl
  have hx2 : x 2 = b3 := rfl; have hx3 : x 3 = b4 := rfl; have hx4 : x 4 = b5 := rfl
  refine drop8_no_real_sol x ?_ ?_ ?_ ?_ ?_ ?_
  · have h_ev : polyEval 5 x initDrop8_0 =
        (4) * ((1440 : ℝ) * wZetaCoeff u v 4 + 2 * (-231 : ℝ)) := by
      simp only [initDrop8_0, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (1440 : ℝ) * wZetaCoeff u v 4 + 2 * (-231 : ℝ) = 0 := by
      have h := hc 4
      rw [listProdLin_drop8_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop8_1 =
        (1/8) * ((1440 : ℝ) * wZetaCoeff u v 5 + 2 * (252 : ℝ)) := by
      simp only [initDrop8_1, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (1440 : ℝ) * wZetaCoeff u v 5 + 2 * (252 : ℝ) = 0 := by
      have h := hc 5
      rw [listProdLin_drop8_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop8_2 =
        (1/2) * ((1440 : ℝ) * wZetaCoeff u v 6 + 2 * (114 : ℝ)) := by
      simp only [initDrop8_2, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (1440 : ℝ) * wZetaCoeff u v 6 + 2 * (114 : ℝ) = 0 := by
      have h := hc 6
      rw [listProdLin_drop8_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop8_3 =
        (1/36) * ((1440 : ℝ) * wZetaCoeff u v 7 + 2 * (18 : ℝ)) := by
      simp only [initDrop8_3, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (1440 : ℝ) * wZetaCoeff u v 7 + 2 * (18 : ℝ) = 0 := by
      have h := hc 7
      rw [listProdLin_drop8_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop8_4 =
        (1/2) * ((1440 : ℝ) * wZetaCoeff u v 8 + 2 * (1 : ℝ)) := by
      simp only [initDrop8_4, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    have hWraw : (1440 : ℝ) * wZetaCoeff u v 8 + 2 * (1 : ℝ) = 0 := by
      have h := hc 8
      rw [listProdLin_drop8_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 5 x initDrop8_5 = (9000) * wImag u v := by
      simp only [initDrop8_5, polyEval, monEval, monEvalAux, wImag, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4]; ring
    rw [h_ev, hI, mul_zero]

private lemma subcase4a_impossible (u v : Fin 7 → ℝ)
    (hu0 : u 0 = 1) (hu2 : u 2 = 0)
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) (hv2 : v 2 = 1)
    (hW : Polynomial.C (-5760 : ℝ) * wZetaTilde u v =
      Polynomial.C (-4 : ℝ) * Polynomial.X * P9)
    (hI : wImag u v = 0) : False := by
  set a1 := u 1; set a3 := u 3; set a4 := u 4; set a5 := u 5; set a6 := u 6
  set b3 := v 3; set b4 := v 4; set b5 := v 5; set b6 := v 6
  have hc : ∀ k : ℕ, (-5760 : ℝ) * wZetaCoeff u v (k + 1) = (-4 : ℝ) * P9.coeff k := fun k => by
    have h := congrArg (fun P => P.coeff (k + 1)) hW
    simp only [Polynomial.coeff_C_mul, wZetaTilde_coeff, mul_assoc, Polynomial.coeff_X_mul] at h
    exact h
  have hW2 := hc 1
  rw [P9_eq] at hW2
  simp only [wZetaCoeff, pluck, hu0, hu2, hv0, hv1, hv2,
    Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_C] at hW2
  norm_num at hW2
  have ha1 : a1 = b3/5 + 7/25 := by linarith
  have hu_vec : u = mkVec7 1 (b3/5 + 7/25) 0 a3 a4 a5 a6 := by
    funext j; fin_cases j
    · exact hu0
    · exact ha1
    · exact hu2
    · rfl
    · rfl
    · rfl
    · rfl
  have hv_vec : v = mkVec7 0 0 1 b3 b4 b5 b6 := by
    funext j; fin_cases j
    · exact hv0
    · exact hv1
    · exact hv2
    · rfl
    · rfl
    · rfl
    · rfl
  let x : Nat → ℝ := fun
    | 0 => a3 | 1 => a4 | 2 => a5 | 3 => a6 | 4 => b3 | 5 => b4 | 6 => b5 | 7 => b6 | _ => 0
  have hx0 : x 0 = a3 := rfl; have hx1 : x 1 = a4 := rfl
  have hx2 : x 2 = a5 := rfl; have hx3 : x 3 = a6 := rfl
  have hx4 : x 4 = b3 := rfl; have hx5 : x 5 = b4 := rfl
  have hx6 : x 6 = b5 := rfl; have hx7 : x 7 = b6 := rfl
  refine subcase4a_no_real_sol x ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have h_ev : polyEval 8 x p4a_0 =
        (1/32) * ((-5760 : ℝ) * wZetaCoeff u v 3 + 4 * (6664 : ℝ)) := by
      simp only [p4a_0, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7]; ring
    have hWraw : (-5760 : ℝ) * wZetaCoeff u v 3 + 4 * (6664 : ℝ) = 0 := by
      have h := hc 2
      rw [P9_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 8 x p4a_1 =
        (-1/16) * ((-5760 : ℝ) * wZetaCoeff u v 4 + 4 * (5228 : ℝ)) := by
      simp only [p4a_1, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7]; ring
    have hWraw : (-5760 : ℝ) * wZetaCoeff u v 4 + 4 * (5228 : ℝ) = 0 := by
      have h := hc 3
      rw [P9_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 8 x p4a_2 =
        (-1/24) * ((-5760 : ℝ) * wZetaCoeff u v 5 + 4 * (-714 : ℝ)) := by
      simp only [p4a_2, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7]; ring
    have hWraw : (-5760 : ℝ) * wZetaCoeff u v 5 + 4 * (-714 : ℝ) = 0 := by
      have h := hc 4
      rw [P9_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 8 x p4a_3 =
        (-1/12) * ((-5760 : ℝ) * wZetaCoeff u v 6 + 4 * (-1239 : ℝ)) := by
      simp only [p4a_3, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7]; ring
    have hWraw : (-5760 : ℝ) * wZetaCoeff u v 6 + 4 * (-1239 : ℝ) = 0 := by
      have h := hc 5
      rw [P9_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 8 x p4a_4 =
        (-1/48) * ((-5760 : ℝ) * wZetaCoeff u v 7 + 4 * (-204 : ℝ)) := by
      simp only [p4a_4, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7]; ring
    have hWraw : (-5760 : ℝ) * wZetaCoeff u v 7 + 4 * (-204 : ℝ) = 0 := by
      have h := hc 6
      rw [P9_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 8 x p4a_5 =
        (1/24) * ((-5760 : ℝ) * wZetaCoeff u v 8 + 4 * (42 : ℝ)) := by
      simp only [p4a_5, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7]; ring
    have hWraw : (-5760 : ℝ) * wZetaCoeff u v 8 + 4 * (42 : ℝ) = 0 := by
      have h := hc 7
      rw [P9_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 8 x p4a_6 =
        (-1/8) * ((-5760 : ℝ) * wZetaCoeff u v 9 + 4 * (14 : ℝ)) := by
      simp only [p4a_6, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7]; ring
    have hWraw : (-5760 : ℝ) * wZetaCoeff u v 9 + 4 * (14 : ℝ) = 0 := by
      have h := hc 8
      rw [P9_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 8 x p4a_7 =
        (-1/4) * ((-5760 : ℝ) * wZetaCoeff u v 10 + 4 * (1 : ℝ)) := by
      simp only [p4a_7, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7]; ring
    have hWraw : (-5760 : ℝ) * wZetaCoeff u v 10 + 4 * (1 : ℝ) = 0 := by
      have h := hc 9
      rw [P9_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 8 x p4a_8 = (25/8) * wImag u v := by
      simp only [p4a_8, polyEval, monEval, monEvalAux, wImag, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7]; ring
    rw [h_ev, hI, mul_zero]

private lemma subcase4b_impossible (u v : Fin 7 → ℝ)
    (hu0 : u 0 = 1) (hu1 : u 1 = 0)
    (hv0 : v 0 = 0) (hv1 : v 1 = 1)
    (hW : Polynomial.C (-5760 : ℝ) * wZetaTilde u v =
      (Polynomial.C ((-5760 : ℝ) * wZetaCoeff u v 10) * Polynomial.X - Polynomial.C 2) * P9)
    (hI : wImag u v = 0) : False := by
  set a2 := u 2; set a3 := u 3; set a4 := u 4; set a5 := u 5; set a6 := u 6
  set b2 := v 2; set b3 := v 3; set b4 := v 4; set b5 := v 5; set b6 := v 6
  have hc : ∀ k : ℕ, (-5760 : ℝ) * wZetaCoeff u v (k + 1) =
      (-5760 : ℝ) * wZetaCoeff u v 10 * P9.coeff k - 2 * P9.coeff (k + 1) := fun k => by
    have h := congrArg (fun P => P.coeff (k + 1)) hW
    simp only [Polynomial.coeff_C_mul, wZetaTilde_coeff, sub_mul, mul_assoc,
      Polynomial.coeff_sub, Polynomial.coeff_X_mul] at h
    linarith
  have hW2 := hc 1; have hW3 := hc 2
  rw [P9_eq] at hW2 hW3
  simp only [wZetaCoeff, pluck, hu0, hu1, hv0, hv1,
    Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_C] at hW2 hW3
  norm_num at hW2 hW3
  have ha2 : a2 = 2520000*a5*b6 - 2520000*a6*b5 - b3/5 + 833/3600 := by linarith
  have ha3 : a3 = -2082500*a5*b6 + 2082500*a6*b5 - 6*b4/5 + 1307/14400 := by linarith
  have hu_vec : u = mkVec7 1 0 (2520000*a5*b6 - 2520000*a6*b5 - b3/5 + 833/3600)
      (-2082500*a5*b6 + 2082500*a6*b5 - 6*b4/5 + 1307/14400) a4 a5 a6 := by
    funext j; fin_cases j
    · exact hu0
    · exact hu1
    · exact ha2
    · exact ha3
    · rfl
    · rfl
    · rfl
  have hv_vec : v = mkVec7 0 1 b2 b3 b4 b5 b6 := by
    funext j; fin_cases j
    · exact hv0
    · exact hv1
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  let x : Nat → ℝ := fun
    | 0 => a4 | 1 => a5 | 2 => a6 | 3 => b2 | 4 => b3 | 5 => b4 | 6 => b5 | 7 => b6 | _ => 0
  have hx0 : x 0 = a4 := rfl; have hx1 : x 1 = a5 := rfl
  have hx2 : x 2 = a6 := rfl; have hx3 : x 3 = b2 := rfl
  have hx4 : x 4 = b3 := rfl; have hx5 : x 5 = b4 := rfl
  have hx6 : x 6 = b5 := rfl; have hx7 : x 7 = b6 := rfl
  refine subcase4b_no_real_sol x ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have h_ev : polyEval 8 x p4b_0 =
        (-1/1152) * ((-5760 : ℝ) * wZetaCoeff u v 1 -
          ((-5760 : ℝ) * wZetaCoeff u v 10 * (-5760 : ℝ) - 2 * (-4032 : ℝ))) := by
      simp only [p4b_0, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7]; ring
    have hWraw : (-5760 : ℝ) * wZetaCoeff u v 1 -
        ((-5760 : ℝ) * wZetaCoeff u v 10 * (-5760 : ℝ) - 2 * (-4032 : ℝ)) = 0 := by
      have h := hc 0
      rw [P9_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 8 x p4b_1 =
        (-1/4) * ((-5760 : ℝ) * wZetaCoeff u v 4 -
          ((-5760 : ℝ) * wZetaCoeff u v 10 * (5228 : ℝ) - 2 * (-714 : ℝ))) := by
      simp only [p4b_1, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7]; ring
    have hWraw : (-5760 : ℝ) * wZetaCoeff u v 4 -
        ((-5760 : ℝ) * wZetaCoeff u v 10 * (5228 : ℝ) - 2 * (-714 : ℝ)) = 0 := by
      have h := hc 3
      rw [P9_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 8 x p4b_2 =
        (-1/2) * ((-5760 : ℝ) * wZetaCoeff u v 5 -
          ((-5760 : ℝ) * wZetaCoeff u v 10 * (-714 : ℝ) - 2 * (-1239 : ℝ))) := by
      simp only [p4b_2, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7]; ring
    have hWraw : (-5760 : ℝ) * wZetaCoeff u v 5 -
        ((-5760 : ℝ) * wZetaCoeff u v 10 * (-714 : ℝ) - 2 * (-1239 : ℝ)) = 0 := by
      have h := hc 4
      rw [P9_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 8 x p4b_3 =
        (1/4) * ((-5760 : ℝ) * wZetaCoeff u v 6 -
          ((-5760 : ℝ) * wZetaCoeff u v 10 * (-1239 : ℝ) - 2 * (-204 : ℝ))) := by
      simp only [p4b_3, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7]; ring
    have hWraw : (-5760 : ℝ) * wZetaCoeff u v 6 -
        ((-5760 : ℝ) * wZetaCoeff u v 10 * (-1239 : ℝ) - 2 * (-204 : ℝ)) = 0 := by
      have h := hc 5
      rw [P9_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 8 x p4b_4 =
        (1/4) * ((-5760 : ℝ) * wZetaCoeff u v 7 -
          ((-5760 : ℝ) * wZetaCoeff u v 10 * (-204 : ℝ) - 2 * (42 : ℝ))) := by
      simp only [p4b_4, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7]; ring
    have hWraw : (-5760 : ℝ) * wZetaCoeff u v 7 -
        ((-5760 : ℝ) * wZetaCoeff u v 10 * (-204 : ℝ) - 2 * (42 : ℝ)) = 0 := by
      have h := hc 6
      rw [P9_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 8 x p4b_5 =
        (-1/4) * ((-5760 : ℝ) * wZetaCoeff u v 8 -
          ((-5760 : ℝ) * wZetaCoeff u v 10 * (42 : ℝ) - 2 * (14 : ℝ))) := by
      simp only [p4b_5, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7]; ring
    have hWraw : (-5760 : ℝ) * wZetaCoeff u v 8 -
        ((-5760 : ℝ) * wZetaCoeff u v 10 * (42 : ℝ) - 2 * (14 : ℝ)) = 0 := by
      have h := hc 7
      rw [P9_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 8 x p4b_6 =
        (-1/2) * ((-5760 : ℝ) * wZetaCoeff u v 9 -
          ((-5760 : ℝ) * wZetaCoeff u v 10 * (14 : ℝ) - 2 * (1 : ℝ))) := by
      simp only [p4b_6, polyEval, monEval, monEvalAux, wZetaCoeff, pluck,
        hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7]; ring
    have hWraw : (-5760 : ℝ) * wZetaCoeff u v 9 -
        ((-5760 : ℝ) * wZetaCoeff u v 10 * (14 : ℝ) - 2 * (1 : ℝ)) = 0 := by
      have h := hc 8
      rw [P9_eq] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; linarith
    rw [h_ev, hWraw, mul_zero]
  · have h_ev : polyEval 8 x p4b_7 = (450) * wImag u v := by
      simp only [p4b_7, p4b_7_c0, p4b_7_c1, List.cons_append, List.nil_append,
        polyEval, monEval, monEvalAux, wImag, pluck, hu_vec, hv_vec, mkVec7]
      norm_num [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7]; ring
    rw [h_ev, hI, mul_zero]

/-! ## Section 6: Main theorem — `vec23C7` is phase-retrievable and pure-state IC in `ℂ⁷` -/

/-- No `ℝ`-linearly independent, `ℂ`-coprime pair `(U, V)` with `deg U, deg V ≤ 6 - deg H`
can satisfy the `9` ray conditions plus the `2i` condition. -/
private lemma no_indep_coprime_solution (H : ℂ[X]) (hHne : H ≠ 0) (U V : ℝ[X])
    (hUdeg : U.natDegree + H.natDegree ≤ 6) (hVdeg : V.natDegree + H.natDegree ≤ 6)
    (hcop : IsCoprime (U.map Complex.ofRealHom) (V.map Complex.ofRealHom))
    (hind : ∀ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) → Polynomial.C α * U + Polynomial.C β * V ≠ 0)
    (hray : ∀ s ∈ rtsList, H.eval ((s : ℂ) * zetaC) = 0 ∨
      (wZetaTilde (fun j => U.coeff j.val) (fun j => V.coeff j.val)).eval s = 0)
    (himag : H.eval (2 * Complex.I) = 0 ∨
      wImag (fun j => U.coeff j.val) (fun j => V.coeff j.val) = 0) : False := by
  classical
  set m := H.natDegree
  set u : Fin 7 → ℝ := fun j => U.coeff j.val
  set v : Fin 7 → ℝ := fun j => V.coeff j.val
  have hU6 : U.natDegree ≤ 6 := by omega
  have hV6 : V.natDegree ≤ 6 := by omega
  have hW_ne : wZetaTilde u v ≠ 0 := wZetaTilde_ne_zero U V hU6 hV6 hcop hind
  have hW_deg : (wZetaTilde u v).natDegree ≤ 10 - 2 * m :=
    wZetaTilde_natDegree_le_of_deg_le u v m
      (fun j hj => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
      (fun j hj => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
  -- Split the 9 ray parameters by whether H vanishes at s * zetaC
  let LH : List ℝ := rtsList.filter (fun s : ℝ => decide (H.eval ((s : ℂ) * zetaC) = 0))
  let LW : List ℝ := rtsList.filter (fun s : ℝ => !decide (H.eval ((s : ℂ) * zetaC) = 0))
  have hsum_len : LH.length + LW.length = 9 := by
    have h9 : rtsList.length = 9 := rfl
    have hpart : ∀ (L : List ℝ) (P : ℝ → Bool),
        (L.filter P).length + (L.filter (fun a => !P a)).length = L.length := by
      intro L P; induction L with
      | nil => rfl
      | cons a as ih => cases hPa : P a <;> simp [hPa] <;> omega
    simpa [LH, LW, h9] using hpart rtsList (fun s => decide (H.eval ((s : ℂ) * zetaC) = 0))
  have hzeta_ne : zetaC ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num [zetaC] at this
  have hLH_le : LH.length ≤ m := by
    let LHc := LH.map (fun s : ℝ => (s : ℂ) * zetaC)
    have hpw : LHc.Pairwise (· ≠ ·) := by
      rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {a b} hab heq => ?_) (rtsList_pairwise.filter _)
      exact hab (Complex.ofReal_injective (mul_right_cancel₀ hzeta_ne heq))
    have hrt : ∀ z ∈ LHc, H.eval z = 0 := by
      intro z hz
      rw [List.mem_map] at hz; rcases hz with ⟨s, hs, rfl⟩
      rw [List.mem_filter] at hs; exact of_decide_eq_true hs.2
    have hdvd := listProdLin_dvd_of_eval_zero LHc H hpw hrt
    have hle := Polynomial.natDegree_le_of_dvd hdvd hHne
    rw [listProdLin_natDegree, List.length_map] at hle
    exact hle
  have hLW_le : LW.length ≤ (wZetaTilde u v).natDegree := by
    have hpw : LW.Pairwise (· ≠ ·) := rtsList_pairwise.filter _
    have hrt : ∀ s ∈ LW, (wZetaTilde u v).eval s = 0 := by
      intro s hs
      rw [List.mem_filter] at hs
      have hHnz : H.eval ((s : ℂ) * zetaC) ≠ 0 := by
        intro hc; simp [hc] at hs
      exact (hray s hs.1).resolve_left hHnz
    have hdvd := listProdLin_dvd_of_eval_zero LW (wZetaTilde u v) hpw hrt
    have hle := Polynomial.natDegree_le_of_dvd hdvd hW_ne
    rwa [listProdLin_natDegree] at hle
  have hm_le_1 : m ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm_le_1 with hm0 | hm1
  · -- Case m = 0: H is a nonzero constant, so H never vanishes!
    have hH_const : H = Polynomial.C (H.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hm0
    have hH0_ne : H.coeff 0 ≠ 0 := by
      intro h; apply hHne; rw [hH_const, h, map_zero]
    have hH_ev_ne : ∀ z : ℂ, H.eval z ≠ 0 := fun z => by
      rw [hH_const, Polynomial.eval_C]; exact hH0_ne
    have hW_all : ∀ s ∈ rtsList, (wZetaTilde u v).eval s = 0 := fun s hs =>
      (hray s hs).resolve_left (hH_ev_ne _)
    have hI0 : wImag u v = 0 := himag.resolve_left (hH_ev_ne _)
    obtain ⟨Q, hWQ⟩ := listProdLin_dvd_of_eval_zero rtsList (wZetaTilde u v) rtsList_pairwise hW_all
    have hQne : Q ≠ 0 := fun h => by rw [h, mul_zero] at hWQ; exact hW_ne hWQ
    have hQdeg : Q.natDegree ≤ 1 := by
      have hd := congrArg Polynomial.natDegree hWQ
      rw [Polynomial.natDegree_mul (listProdLin_ne_zero rtsList) hQne,
        listProdLin_natDegree] at hd
      have h9 : rtsList.length = 9 := rfl
      omega
    have hQlin := eq_linear_of_natDegree_le_one Q hQdeg
    set α := Q.coeff 1
    set β := Q.coeff 0
    have hWQ' : wZetaTilde u v = (Polynomial.C α * Polynomial.X + Polynomial.C β) * P9 := by
      rw [hWQ, hQlin, mul_comm]; rfl
    by_cases hq01 : pluck u v 0 1 = 0
    · -- Subcase 4a: q01 = 0 => β = 0, α ≠ 0, q02 ≠ 0!
      have hc0 := congrArg (fun P => P.coeff 0) hWQ'
      rw [wZetaTilde_coeff, P9_eq] at hc0
      simp only [wZetaCoeff, hq01, mul_zero, Polynomial.mul_coeff_zero,
        Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C,
        Polynomial.coeff_X_pow] at hc0
      norm_num at hc0
      have hβ0 : β = 0 := by linarith
      have hαne : α ≠ 0 := by
        intro hα0; apply hQne; rw [hQlin, hα0, hβ0]; simp
      have hc1 := congrArg (fun P => P.coeff 1) hWQ'
      rw [wZetaTilde_coeff, hβ0, P9_eq] at hc1
      simp only [wZetaCoeff, map_zero, add_zero, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_C] at hc1
      norm_num at hc1
      have hq02 : pluck u v 0 2 ≠ 0 := by
        intro h0; rw [h0] at hc1; apply hαne; linarith
      -- GL₂(ℝ) normalize columns (0, 2)
      let u' : Fin 7 → ℝ := fun j => (v 2 / pluck u v 0 2) * u j + (-(u 2 / pluck u v 0 2)) * v j
      let v' : Fin 7 → ℝ := fun j => (-(v 0 / pluck u v 0 2)) * u j + (u 0 / pluck u v 0 2) * v j
      have hdet : (v 2 / pluck u v 0 2) * (u 0 / pluck u v 0 2) -
          (-(u 2 / pluck u v 0 2)) * (-(v 0 / pluck u v 0 2)) = (pluck u v 0 2)⁻¹ := by
        unfold pluck at hq02 ⊢; field_simp
      have hW' : wZetaTilde u' v' = Polynomial.C ((pluck u v 0 2)⁻¹) * wZetaTilde u v := by
        rw [wZetaTilde_gl2, hdet]
      have hI' : wImag u' v' = 0 := by rw [wImag_gl2, hdet, hI0, mul_zero]
      have hu'0 : u' 0 = 1 := by
        dsimp only [u']; unfold pluck at hq02 ⊢
        calc (v 2 / (u 0 * v 2 - u 2 * v 0)) * u 0 + -(u 2 / (u 0 * v 2 - u 2 * v 0)) * v 0
            = (u 0 * v 2 - u 2 * v 0) / (u 0 * v 2 - u 2 * v 0) := by ring
          _ = 1 := div_self hq02
      have hu'2 : u' 2 = 0 := by
        dsimp only [u']; ring
      have hv'0 : v' 0 = 0 := by
        dsimp only [v']; ring
      have hv'1 : v' 1 = 0 := by
        dsimp only [v']; unfold pluck at hq01 hq02 ⊢
        have : -(v 0 / (u 0 * v 2 - u 2 * v 0)) * u 1 + (u 0 / (u 0 * v 2 - u 2 * v 0)) * v 1 =
            (u 0 * v 1 - u 1 * v 0) / (u 0 * v 2 - u 2 * v 0) := by ring
        rw [this, hq01, zero_div]
      have hv'2 : v' 2 = 1 := by
        dsimp only [v']; unfold pluck at hq02 ⊢
        calc -(v 0 / (u 0 * v 2 - u 2 * v 0)) * u 2 + (u 0 / (u 0 * v 2 - u 2 * v 0)) * v 2
            = (u 0 * v 2 - u 2 * v 0) / (u 0 * v 2 - u 2 * v 0) := by ring
          _ = 1 := div_self hq02
      have hW_eq' : Polynomial.C (-5760 : ℝ) * wZetaTilde u' v' =
          Polynomial.C (-4 : ℝ) * Polynomial.X * P9 := by
        rw [hW', hWQ', hβ0]
        have hα_rel : (-5760 : ℝ) * ((pluck u v 0 2)⁻¹ * α) = -4 := by
          have : (-5760 : ℝ) * α = -4 * pluck u v 0 2 := by linarith
          calc (-5760 : ℝ) * ((pluck u v 0 2)⁻¹ * α)
              = (pluck u v 0 2)⁻¹ * ((-5760 : ℝ) * α) := by ring
            _ = (pluck u v 0 2)⁻¹ * (-4 * pluck u v 0 2) := by rw [this]
            _ = -4 := by field_simp
        calc Polynomial.C (-5760 : ℝ) *
              (Polynomial.C (pluck u v 0 2)⁻¹ *
                ((Polynomial.C α * Polynomial.X + Polynomial.C 0) * P9))
            = Polynomial.C ((-5760 : ℝ) * ((pluck u v 0 2)⁻¹ * α)) * Polynomial.X * P9 := by
              simp only [map_zero, add_zero, map_mul]; ring
          _ = Polynomial.C (-4 : ℝ) * Polynomial.X * P9 := by rw [hα_rel]
      exact subcase4a_impossible u' v' hu'0 hu'2 hv'0 hv'1 hv'2 hW_eq' hI'
    · -- Subcase 4b: q01 ≠ 0! GL₂(ℝ) normalize columns (0, 1)
      let u' : Fin 7 → ℝ := fun j => (v 1 / pluck u v 0 1) * u j + (-(u 1 / pluck u v 0 1)) * v j
      let v' : Fin 7 → ℝ := fun j => (-(v 0 / pluck u v 0 1)) * u j + (u 0 / pluck u v 0 1) * v j
      have hdet : (v 1 / pluck u v 0 1) * (u 0 / pluck u v 0 1) -
          (-(u 1 / pluck u v 0 1)) * (-(v 0 / pluck u v 0 1)) = (pluck u v 0 1)⁻¹ := by
        unfold pluck at hq01 ⊢; field_simp
      have hW' : wZetaTilde u' v' = Polynomial.C ((pluck u v 0 1)⁻¹) * wZetaTilde u v := by
        rw [wZetaTilde_gl2, hdet]
      have hI' : wImag u' v' = 0 := by rw [wImag_gl2, hdet, hI0, mul_zero]
      have hu'0 : u' 0 = 1 := by
        dsimp only [u']; unfold pluck at hq01 ⊢
        calc (v 1 / (u 0 * v 1 - u 1 * v 0)) * u 0 + -(u 1 / (u 0 * v 1 - u 1 * v 0)) * v 0
            = (u 0 * v 1 - u 1 * v 0) / (u 0 * v 1 - u 1 * v 0) := by ring
          _ = 1 := div_self hq01
      have hu'1 : u' 1 = 0 := by
        dsimp only [u']; ring
      have hv'0 : v' 0 = 0 := by
        dsimp only [v']; ring
      have hv'1 : v' 1 = 1 := by
        dsimp only [v']; unfold pluck at hq01 ⊢
        calc -(v 0 / (u 0 * v 1 - u 1 * v 0)) * u 1 + (u 0 / (u 0 * v 1 - u 1 * v 0)) * v 1
            = (u 0 * v 1 - u 1 * v 0) / (u 0 * v 1 - u 1 * v 0) := by ring
          _ = 1 := div_self hq01
      set α' := (pluck u v 0 1)⁻¹ * α
      set β' := (pluck u v 0 1)⁻¹ * β
      have hW_lin : wZetaTilde u' v' = (Polynomial.C α' * Polynomial.X + Polynomial.C β') * P9 := by
        rw [hW', hWQ']
        simp only [α', β', map_mul]; ring
      have hc0 := congrArg (fun P => P.coeff 0) hW_lin
      rw [wZetaTilde_coeff, P9_eq] at hc0
      simp only [wZetaCoeff, pluck, hu'0, hu'1, hv'0, hv'1, Polynomial.mul_coeff_zero,
        Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C,
        Polynomial.coeff_X_pow] at hc0
      norm_num at hc0
      have hβ'_eq : (-5760 : ℝ) * β' = -2 := by linarith
      have hc10 := congrArg (fun P => P.coeff 10) hW_lin
      rw [wZetaTilde_coeff] at hc10
      have hα'_eq : wZetaCoeff u' v' 10 = α' := by
        rw [hc10]
        have h9c : P9.coeff 9 = 1 := by
          rw [P9_eq]; simp [Polynomial.coeff_X_pow]
        have h10c : P9.coeff 10 = 0 := by
          rw [P9_eq]; simp [Polynomial.coeff_X_pow]
        simp only [add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul, h9c, h10c]
        ring
      have hW_eq' : Polynomial.C (-5760 : ℝ) * wZetaTilde u' v' =
          (Polynomial.C ((-5760 : ℝ) * wZetaCoeff u' v' 10) * Polynomial.X -
            Polynomial.C 2) * P9 := by
        rw [hW_lin, hα'_eq]
        calc Polynomial.C (-5760 : ℝ) * ((Polynomial.C α' * Polynomial.X + Polynomial.C β') * P9)
            = (Polynomial.C ((-5760 : ℝ) * α') * Polynomial.X +
                Polynomial.C ((-5760 : ℝ) * β')) * P9 := by
              simp only [map_mul]; ring
          _ = (Polynomial.C ((-5760 : ℝ) * α') * Polynomial.X - Polynomial.C 2) * P9 := by
              rw [hβ'_eq, Polynomial.C_neg, sub_eq_add_neg]
      exact subcase4b_impossible u' v' hu'0 hu'1 hv'0 hv'1 hW_eq' hI'
  · -- Case m = 1: H has exactly 1 root s_r * zetaC among the 9 ray points!
    have hLH_eq1 : LH.length = 1 := by omega
    obtain ⟨sr, hLH_eq⟩ := List.length_eq_one_iff.mp hLH_eq1
    have hsr_mem : sr ∈ LH := by rw [hLH_eq]; exact List.mem_cons_self ..
    rw [List.mem_filter] at hsr_mem
    have hH_sr : H.eval ((sr : ℂ) * zetaC) = 0 := of_decide_eq_true hsr_mem.2
    -- Since deg H = 1, H has NO other roots anywhere in ℂ!
    have hH_other_ne : ∀ z : ℂ, z ≠ (sr : ℂ) * zetaC → H.eval z ≠ 0 := by
      intro z hne hHz
      have h2 := eq_zero_of_roots_gt_natDegree H [(sr : ℂ) * zetaC, z]
        (by simp [hne.symm])
        (fun a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact hH_sr
          · exact hHz)
        (by simp [m, hm1])
      exact hHne h2
    have hsr_ne0 : sr ≠ 0 := by
      have hmem := hsr_mem.1
      unfold rtsList at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have h2I_ne : (2 * Complex.I) ≠ (sr : ℂ) * zetaC := by
      intro h
      have hre := congrArg Complex.re h
      simp [zetaC] at hre
      exact hsr_ne0 hre.symm
    have hI0 : wImag u v = 0 := himag.resolve_left (hH_other_ne _ h2I_ne)
    have hU5 : u 6 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hV5 : v 6 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    -- Generic handler for any drop list L8 of length 8 with sr ∉ L8 and L8 ⊆ rtsList
    have hhandle_drop : ∀ (L8 : List ℝ), L8.length = 8 → L8.Pairwise (· ≠ ·) →
        (∀ s ∈ L8, s ∈ rtsList ∧ s ≠ sr) →
        (listProdLin L8).coeff 0 ≠ 0 →
        ∃ (u' v' : Fin 7 → ℝ),
          u' 0 = 1 ∧ u' 1 = 0 ∧ u' 6 = 0 ∧ v' 0 = 0 ∧ v' 1 = 1 ∧ v' 6 = 0 ∧
          Polynomial.C ((listProdLin L8).coeff 0) * wZetaTilde u' v' =
            Polynomial.C (-2 : ℝ) * listProdLin L8 ∧
          wImag u' v' = 0 := by
      intro L8 hL8_len hL8_pw hL8_sub hP0_ne
      have hW_L8 : ∀ s ∈ L8, (wZetaTilde u v).eval s = 0 := by
        intro s hs
        obtain ⟨hs_mem, hs_ne⟩ := hL8_sub s hs
        have hne_z : (s : ℂ) * zetaC ≠ (sr : ℂ) * zetaC := fun hc =>
          hs_ne (Complex.ofReal_injective (mul_right_cancel₀ hzeta_ne hc))
        exact (hray s hs_mem).resolve_left (hH_other_ne _ hne_z)
      obtain ⟨Q, hWQ⟩ := listProdLin_dvd_of_eval_zero L8 (wZetaTilde u v) hL8_pw hW_L8
      have hQne : Q ≠ 0 := fun h => by rw [h, mul_zero] at hWQ; exact hW_ne hWQ
      have hQdeg : Q.natDegree = 0 := by
        have hd := congrArg Polynomial.natDegree hWQ
        rw [Polynomial.natDegree_mul (listProdLin_ne_zero L8) hQne,
          listProdLin_natDegree, hL8_len] at hd
        omega
      set γ := Q.coeff 0
      have hQ_C : Q = Polynomial.C γ := Polynomial.eq_C_of_natDegree_eq_zero hQdeg
      have hγ_ne : γ ≠ 0 := fun h => by apply hQne; rw [hQ_C, h, map_zero]
      have hWQ' : wZetaTilde u v = Polynomial.C γ * listProdLin L8 := by
        rw [hWQ, hQ_C, mul_comm]
      have hc0 := congrArg (fun P => P.coeff 0) hWQ'
      rw [wZetaTilde_coeff, Polynomial.coeff_C_mul] at hc0
      simp only [wZetaCoeff] at hc0
      have hq01 : pluck u v 0 1 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hc0
        exact mul_ne_zero hγ_ne hP0_ne hc0.symm
      let u' : Fin 7 → ℝ := fun j => (v 1 / pluck u v 0 1) * u j + (-(u 1 / pluck u v 0 1)) * v j
      let v' : Fin 7 → ℝ := fun j => (-(v 0 / pluck u v 0 1)) * u j + (u 0 / pluck u v 0 1) * v j
      have hdet : (v 1 / pluck u v 0 1) * (u 0 / pluck u v 0 1) -
          (-(u 1 / pluck u v 0 1)) * (-(v 0 / pluck u v 0 1)) = (pluck u v 0 1)⁻¹ := by
        unfold pluck at hq01 ⊢; field_simp
      have hW' : wZetaTilde u' v' = Polynomial.C ((pluck u v 0 1)⁻¹) * wZetaTilde u v := by
        rw [wZetaTilde_gl2, hdet]
      refine ⟨u', v', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [u']; unfold pluck at hq01 ⊢
        calc (v 1 / (u 0 * v 1 - u 1 * v 0)) * u 0 + -(u 1 / (u 0 * v 1 - u 1 * v 0)) * v 0
            = (u 0 * v 1 - u 1 * v 0) / (u 0 * v 1 - u 1 * v 0) := by ring
          _ = 1 := div_self hq01
      · dsimp only [u']; ring
      · dsimp only [u']; rw [hU5, hV5]; ring
      · dsimp only [v']; ring
      · dsimp only [v']; unfold pluck at hq01 ⊢
        calc -(v 0 / (u 0 * v 1 - u 1 * v 0)) * u 1 + (u 0 / (u 0 * v 1 - u 1 * v 0)) * v 1
            = (u 0 * v 1 - u 1 * v 0) / (u 0 * v 1 - u 1 * v 0) := by ring
          _ = 1 := div_self hq01
      · dsimp only [v']; rw [hU5, hV5]; ring
      · rw [hW', hWQ']
        have hrel : (listProdLin L8).coeff 0 * ((pluck u v 0 1)⁻¹ * γ) = -2 := by
          calc (listProdLin L8).coeff 0 * ((pluck u v 0 1)⁻¹ * γ)
              = (pluck u v 0 1)⁻¹ * (γ * (listProdLin L8).coeff 0) := by ring
            _ = (pluck u v 0 1)⁻¹ * (-2 * pluck u v 0 1) := by rw [← hc0]
            _ = -2 := by field_simp
        calc Polynomial.C ((listProdLin L8).coeff 0) *
              (Polynomial.C (pluck u v 0 1)⁻¹ * (Polynomial.C γ * listProdLin L8))
            = Polynomial.C ((listProdLin L8).coeff 0 * ((pluck u v 0 1)⁻¹ * γ)) *
                listProdLin L8 := by simp only [map_mul]; ring
          _ = Polynomial.C (-2 : ℝ) * listProdLin L8 := by rw [hrel]
      · rw [wImag_gl2, hdet, hI0, mul_zero]
    -- Dispatch across the 9 values of sr ∈ rtsList!
    have hmem := hsr_mem.1
    unfold rtsList at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨u', v', hu0, hu1, hu6, hv0, hv1, hv6, hW', hI'⟩ :=
        hhandle_drop rtsDrop0 rfl rtsDrop0_pairwise
          (fun s hs => by
            unfold rtsDrop0 at hs; unfold rtsList
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
            rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact ⟨by simp, by norm_num⟩)
          (by rw [listProdLin_drop0_coeff_zero]; norm_num)
      rw [listProdLin_drop0_coeff_zero] at hW'
      exact m1_drop0_impossible u' v' hu0 hu1 hu6 hv0 hv1 hv6 hW' hI'
    · obtain ⟨u', v', hu0, hu1, hu6, hv0, hv1, hv6, hW', hI'⟩ :=
        hhandle_drop rtsDrop1 rfl rtsDrop1_pairwise
          (fun s hs => by
            unfold rtsDrop1 at hs; unfold rtsList
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
            rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact ⟨by simp, by norm_num⟩)
          (by rw [listProdLin_drop1_coeff_zero]; norm_num)
      rw [listProdLin_drop1_coeff_zero] at hW'
      exact m1_drop1_impossible u' v' hu0 hu1 hu6 hv0 hv1 hv6 hW' hI'
    · obtain ⟨u', v', hu0, hu1, hu6, hv0, hv1, hv6, hW', hI'⟩ :=
        hhandle_drop rtsDrop2 rfl rtsDrop2_pairwise
          (fun s hs => by
            unfold rtsDrop2 at hs; unfold rtsList
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
            rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact ⟨by simp, by norm_num⟩)
          (by rw [listProdLin_drop2_coeff_zero]; norm_num)
      rw [listProdLin_drop2_coeff_zero] at hW'
      exact m1_drop2_impossible u' v' hu0 hu1 hu6 hv0 hv1 hv6 hW' hI'
    · obtain ⟨u', v', hu0, hu1, hu6, hv0, hv1, hv6, hW', hI'⟩ :=
        hhandle_drop rtsDrop3 rfl rtsDrop3_pairwise
          (fun s hs => by
            unfold rtsDrop3 at hs; unfold rtsList
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
            rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact ⟨by simp, by norm_num⟩)
          (by rw [listProdLin_drop3_coeff_zero]; norm_num)
      rw [listProdLin_drop3_coeff_zero] at hW'
      exact m1_drop3_impossible u' v' hu0 hu1 hu6 hv0 hv1 hv6 hW' hI'
    · obtain ⟨u', v', hu0, hu1, hu6, hv0, hv1, hv6, hW', hI'⟩ :=
        hhandle_drop rtsDrop4 rfl rtsDrop4_pairwise
          (fun s hs => by
            unfold rtsDrop4 at hs; unfold rtsList
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
            rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact ⟨by simp, by norm_num⟩)
          (by rw [listProdLin_drop4_coeff_zero]; norm_num)
      rw [listProdLin_drop4_coeff_zero] at hW'
      exact m1_drop4_impossible u' v' hu0 hu1 hu6 hv0 hv1 hv6 hW' hI'
    · obtain ⟨u', v', hu0, hu1, hu6, hv0, hv1, hv6, hW', hI'⟩ :=
        hhandle_drop rtsDrop5 rfl rtsDrop5_pairwise
          (fun s hs => by
            unfold rtsDrop5 at hs; unfold rtsList
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
            rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact ⟨by simp, by norm_num⟩)
          (by rw [listProdLin_drop5_coeff_zero]; norm_num)
      rw [listProdLin_drop5_coeff_zero] at hW'
      exact m1_drop5_impossible u' v' hu0 hu1 hu6 hv0 hv1 hv6 hW' hI'
    · obtain ⟨u', v', hu0, hu1, hu6, hv0, hv1, hv6, hW', hI'⟩ :=
        hhandle_drop rtsDrop6 rfl rtsDrop6_pairwise
          (fun s hs => by
            unfold rtsDrop6 at hs; unfold rtsList
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
            rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact ⟨by simp, by norm_num⟩)
          (by rw [listProdLin_drop6_coeff_zero]; norm_num)
      rw [listProdLin_drop6_coeff_zero] at hW'
      exact m1_drop6_impossible u' v' hu0 hu1 hu6 hv0 hv1 hv6 hW' hI'
    · obtain ⟨u', v', hu0, hu1, hu6, hv0, hv1, hv6, hW', hI'⟩ :=
        hhandle_drop rtsDrop7 rfl rtsDrop7_pairwise
          (fun s hs => by
            unfold rtsDrop7 at hs; unfold rtsList
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
            rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact ⟨by simp, by norm_num⟩)
          (by rw [listProdLin_drop7_coeff_zero]; norm_num)
      rw [listProdLin_drop7_coeff_zero] at hW'
      exact m1_drop7_impossible u' v' hu0 hu1 hu6 hv0 hv1 hv6 hW' hI'
    · obtain ⟨u', v', hu0, hu1, hu6, hv0, hv1, hv6, hW', hI'⟩ :=
        hhandle_drop rtsDrop8 rfl rtsDrop8_pairwise
          (fun s hs => by
            unfold rtsDrop8 at hs; unfold rtsList
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
            rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact ⟨by simp, by norm_num⟩)
          (by rw [listProdLin_drop8_coeff_zero]; norm_num)
      rw [listProdLin_drop8_coeff_zero] at hW'
      exact m1_drop8_impossible u' v' hu0 hu1 hu6 hv0 hv1 hv6 hW' hI'

/-- **Main Theorem:** The explicit `23`-vector frame `vec23C7` is phase-retrievable
on `ℂ⁷`, proving for the first time that `m_ℂ(7) ≤ 23 = 4 · 7 - 5 < 24 = 4d - 4`. -/
theorem phase_retrieval_23_vectors_C7 : IsPhaseRetrievable7 vec23C7 := by
  intro x y hmeas
  set f : ℂ[X] := vecToPoly x
  set g : ℂ[X] := vecToPoly y
  have hpt : ∀ r : Fin 23, ‖f.eval (pts23C7 r)‖ ^ 2 = ‖g.eval (pts23C7 r)‖ ^ 2 := fun r => by
    have hr := congrFun hmeas r
    simpa [phaseMeas7, vec23C7, hinner7_vand7, f, g] using hr
  -- Step 1: 13 real points force f * conj(f) = g * conj(g)
  have hff_eq_gg : f * polyConj f = g * polyConj g := by
    let D : ℂ[X] := f * polyConj f - g * polyConj g
    have hD_deg : D.natDegree ≤ 12 := by
      have hf6 : f.natDegree ≤ 6 := vecToPoly_natDegree_le x
      have hg6 : g.natDegree ≤ 6 := vecToPoly_natDegree_le y
      have h1 : (f * polyConj f).natDegree ≤ 12 := by
        refine le_trans (Polynomial.natDegree_mul_le) ?_
        rw [polyConj_natDegree]; omega
      have h2 : (g * polyConj g).natDegree ≤ 12 := by
        refine le_trans (Polynomial.natDegree_mul_le) ?_
        rw [polyConj_natDegree]; omega
      exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le h1 h2)
    let L13 : List ℂ := [-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6]
    have hL13_pw : L13.Pairwise (· ≠ ·) := by
      unfold L13; norm_num
    have hD_roots : ∀ z ∈ L13, D.eval z = 0 := by
      have hreal_pt : ∀ (r : Fin 23) (t : ℝ) (z : ℂ), z = (t : ℂ) → pts23C7 r = z →
          D.eval z = 0 := by
        intro r t z hzt hpt_eq
        rw [hzt]
        simp only [D, Polynomial.eval_sub, eval_mul_polyConj_real]
        rw [← hzt, ← hpt_eq, hpt r, sub_self]
      intro z hz
      unfold L13 at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hreal_pt 0 (-6) (-6) (by norm_num) (by simp [pts23C7])
      · exact hreal_pt 1 (-5) (-5) (by norm_num) (by simp [pts23C7])
      · exact hreal_pt 2 (-4) (-4) (by norm_num) (by simp [pts23C7])
      · exact hreal_pt 3 (-3) (-3) (by norm_num) (by simp [pts23C7])
      · exact hreal_pt 4 (-2) (-2) (by norm_num) (by simp [pts23C7])
      · exact hreal_pt 5 (-1) (-1) (by norm_num) (by simp [pts23C7])
      · exact hreal_pt 6 0 0 (by norm_num) (by simp [pts23C7])
      · exact hreal_pt 7 1 1 (by norm_num) (by simp [pts23C7])
      · exact hreal_pt 8 2 2 (by norm_num) (by simp [pts23C7])
      · exact hreal_pt 9 3 3 (by norm_num) (by simp [pts23C7])
      · exact hreal_pt 10 4 4 (by norm_num) (by simp [pts23C7])
      · exact hreal_pt 11 5 5 (by norm_num) (by simp [pts23C7])
      · exact hreal_pt 12 6 6 (by norm_num) (by simp [pts23C7])
    have hD0 : D = 0 := eq_zero_of_roots_gt_natDegree D L13 hL13_pw hD_roots (by simp [L13]; omega)
    exact sub_eq_zero.mp hD0
  -- Helper: extracting y = θ * x from g = C θ * f
  have hfrom_poly : ∀ θ : ℂ, ‖θ‖ = 1 → g = Polynomial.C θ * f →
      ∃ θ' : ℂ, ‖θ'‖ = 1 ∧ y = fun j => θ' * x j := fun θ hθ hgf => by
    refine ⟨θ, hθ, funext fun j => ?_⟩
    have hc := congrArg (fun P => P.coeff j.val) hgf
    rw [vecToPoly_coeff, Polynomial.coeff_C_mul, vecToPoly_coeff] at hc
    exact hc
  -- Step 2: Handle f = 0
  by_cases hf0 : f = 0
  · have hg0 : g = 0 := by
      rw [hf0, zero_mul] at hff_eq_gg
      rcases mul_eq_zero.mp hff_eq_gg.symm with h | h
      · exact h
      · exact (polyConj_eq_zero_iff g).mp h
    exact hfrom_poly 1 norm_one (by rw [hf0, hg0, mul_zero])
  have hg0 : g ≠ 0 := by
    intro h; rw [h, zero_mul] at hff_eq_gg
    rcases mul_eq_zero.mp hff_eq_gg with h1 | h2
    · exact hf0 h1
    · exact hf0 ((polyConj_eq_zero_iff f).mp h2)
  -- Step 3: GCD factorization f = H * p, g = C c * H * polyConj p with ‖c‖ = 1
  set H : ℂ[X] := EuclideanDomain.gcd f g
  have hHne : H ≠ 0 := fun h => hf0 (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left f g))
  obtain ⟨p, hfp⟩ := EuclideanDomain.gcd_dvd_left f g
  obtain ⟨q, hgq⟩ := EuclideanDomain.gcd_dvd_right f g
  have hpne : p ≠ 0 := fun h => hf0 (by rw [hfp, h, mul_zero])
  have hqne : q ≠ 0 := fun h => hg0 (by rw [hgq, h, mul_zero])
  have hcop_pq : IsCoprime p q := by
    refine ⟨EuclideanDomain.gcdA f g, EuclideanDomain.gcdB f g, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab f g
    have hmul : H * (EuclideanDomain.gcdA f g * p + EuclideanDomain.gcdB f g * q) = H * 1 := by
      calc H * (EuclideanDomain.gcdA f g * p + EuclideanDomain.gcdB f g * q)
          = (H * p) * EuclideanDomain.gcdA f g + (H * q) * EuclideanDomain.gcdB f g := by ring
        _ = f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g := by rw [← hfp, ← hgq]
        _ = H := hbez.symm
        _ = H * 1 := (mul_one H).symm
    exact mul_left_cancel₀ hHne hmul
  have hpp_eq_qq : p * polyConj p = q * polyConj q := by
    have hH2_ne : H * polyConj H ≠ 0 := mul_ne_zero hHne (mt (polyConj_eq_zero_iff H).mp hHne)
    have hmul : (H * polyConj H) * (p * polyConj p) = (H * polyConj H) * (q * polyConj q) := by
      calc (H * polyConj H) * (p * polyConj p)
          = (H * p) * polyConj (H * p) := by rw [polyConj_mul]; ring
        _ = f * polyConj f := by rw [← hfp]
        _ = g * polyConj g := hff_eq_gg
        _ = (H * q) * polyConj (H * q) := by rw [← hgq]
        _ = (H * polyConj H) * (q * polyConj q) := by rw [polyConj_mul]; ring
    exact mul_left_cancel₀ hH2_ne hmul
  have hp_dvd_cq : p ∣ polyConj q := hcop_pq.dvd_of_dvd_mul_left ⟨polyConj p, hpp_eq_qq.symm⟩
  have hq_dvd_cp : q ∣ polyConj p := hcop_pq.symm.dvd_of_dvd_mul_left ⟨polyConj q, hpp_eq_qq⟩
  have hcq_dvd_p : polyConj q ∣ p := by
    obtain ⟨w, hw⟩ := hq_dvd_cp
    refine ⟨polyConj w, ?_⟩
    have := congrArg polyConj hw
    rw [polyConj_polyConj, polyConj_mul] at this
    exact this
  obtain ⟨uP, huP⟩ := hp_dvd_cq
  obtain ⟨vP, hvP⟩ := hcq_dvd_p
  have huv1 : uP * vP = 1 := by
    have : p * (uP * vP) = p * 1 := by
      calc p * (uP * vP) = (p * uP) * vP := by ring
        _ = polyConj q * vP := by rw [← huP]
        _ = p := hvP.symm
        _ = p * 1 := (mul_one p).symm
    exact mul_left_cancel₀ hpne this
  have huP_ne : uP ≠ 0 := fun h => by rw [h, zero_mul] at huv1; exact zero_ne_one huv1
  have hvP_ne : vP ≠ 0 := fun h => by rw [h, mul_zero] at huv1; exact zero_ne_one huv1
  have huP_deg : uP.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree huv1
    rw [Polynomial.natDegree_mul huP_ne hvP_ne, Polynomial.natDegree_one] at hd
    omega
  set c : ℂ := star (uP.coeff 0)
  have hq_eq : q = Polynomial.C c * polyConj p := by
    have huP_C : uP = Polynomial.C (uP.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero huP_deg
    have := congrArg polyConj huP
    rw [polyConj_polyConj, huP_C, polyConj_mul, polyConj_C, mul_comm] at this
    exact this
  have hc_norm : ‖c‖ = 1 := by
    have hmul : Polynomial.C (c * star c) * (p * polyConj p) =
        Polynomial.C 1 * (p * polyConj p) := by
      calc Polynomial.C (c * star c) * (p * polyConj p)
          = (Polynomial.C c * polyConj p) * polyConj (Polynomial.C c * polyConj p) := by
            rw [polyConj_mul, polyConj_C, polyConj_polyConj, map_mul]; ring
        _ = q * polyConj q := by rw [← hq_eq]
        _ = p * polyConj p := hpp_eq_qq.symm
        _ = Polynomial.C 1 * (p * polyConj p) := by simp
    have hpp_ne : p * polyConj p ≠ 0 := mul_ne_zero hpne (mt (polyConj_eq_zero_iff p).mp hpne)
    have hc1 : c * star c = 1 := Polynomial.C_injective (mul_right_cancel₀ hpp_ne hmul)
    rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm] at hc1
    have hsq : ‖c‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using hc1)
    nlinarith [norm_nonneg c]
  have hc_ne : c ≠ 0 := fun h => by rw [h, norm_zero] at hc_norm; norm_num at hc_norm
  -- Step 4: Split p = U + i V and test ℝ-linear dependence of (U, V)
  set U : ℝ[X] := rePoly p
  set V : ℝ[X] := imPoly p
  by_cases hdep : ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ Polynomial.C α * U + Polynomial.C β * V = 0
  · -- Linearly dependent => g = C (c * ω) * f with ‖c * ω‖ = 1!
    rcases hdep with ⟨α, β, hab, hlin⟩
    have hlinC : Polynomial.C (α : ℂ) * (U.map Complex.ofRealHom) +
        Polynomial.C (β : ℂ) * (V.map Complex.ofRealHom) = 0 := by
      have := congrArg (Polynomial.map Complex.ofRealHom) hlin
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] using this
    let w : ℂ := (α : ℂ) + (β : ℂ) * Complex.I
    have hw_ne : w ≠ 0 := by
      intro hw
      have hre := congrArg Complex.re hw
      have him := congrArg Complex.im hw
      simp [w] at hre him
      rcases hab with h | h <;> exact h (by assumption)
    let ω : ℂ := -((star w) / w)
    have hω_norm : ‖ω‖ = 1 := by
      simp only [ω, norm_neg, norm_div, Complex.star_def, Complex.norm_conj]
      exact div_self (norm_ne_zero_iff.mpr hw_ne)
    have hcp_eq : polyConj p = Polynomial.C ω * p := by
      have h1 : Polynomial.C w * polyConj p = Polynomial.C (-(star w)) * p := by
        have hpU : p = U.map Complex.ofRealHom + Polynomial.C Complex.I * V.map Complex.ofRealHom :=
          eq_rePoly_add_I_imPoly p
        have hcpU : polyConj p =
            U.map Complex.ofRealHom - Polynomial.C Complex.I * V.map Complex.ofRealHom :=
          polyConj_eq_rePoly_sub_I_imPoly p
        rw [hcpU, hpU]
        have hws : star w = (α : ℂ) - (β : ℂ) * Complex.I := by
          simp [w, Complex.conj_I, sub_eq_add_neg]
        rw [hws]
        change Polynomial.C ((α : ℂ) + (β : ℂ) * Complex.I) *
              (U.map Complex.ofRealHom - Polynomial.C Complex.I * V.map Complex.ofRealHom) =
            Polynomial.C (-((α : ℂ) - (β : ℂ) * Complex.I)) *
              (U.map Complex.ofRealHom + Polynomial.C Complex.I * V.map Complex.ofRealHom)
        have hI2 : Polynomial.C Complex.I * Polynomial.C Complex.I = (-1 : ℂ[X]) := by
          rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
        calc Polynomial.C ((α : ℂ) + (β : ℂ) * Complex.I) *
              (U.map Complex.ofRealHom - Polynomial.C Complex.I * V.map Complex.ofRealHom)
            = (Polynomial.C (α : ℂ) * U.map Complex.ofRealHom +
                Polynomial.C (β : ℂ) * V.map Complex.ofRealHom) +
              Polynomial.C Complex.I * (Polynomial.C (β : ℂ) * U.map Complex.ofRealHom -
                Polynomial.C (α : ℂ) * V.map Complex.ofRealHom) := by
              simp only [map_add, map_mul]
              linear_combination (Polynomial.C (β : ℂ) * V.map Complex.ofRealHom) * (-hI2)
          _ = Polynomial.C Complex.I * (Polynomial.C (β : ℂ) * U.map Complex.ofRealHom -
                Polynomial.C (α : ℂ) * V.map Complex.ofRealHom) := by rw [hlinC, zero_add]
          _ = -(Polynomial.C (α : ℂ) * U.map Complex.ofRealHom +
                Polynomial.C (β : ℂ) * V.map Complex.ofRealHom) +
              Polynomial.C Complex.I * (Polynomial.C (β : ℂ) * U.map Complex.ofRealHom -
                Polynomial.C (α : ℂ) * V.map Complex.ofRealHom) := by rw [hlinC, neg_zero, zero_add]
          _ = Polynomial.C (-((α : ℂ) - (β : ℂ) * Complex.I)) *
                (U.map Complex.ofRealHom + Polynomial.C Complex.I * V.map Complex.ofRealHom) := by
              simp only [map_neg, map_sub, map_mul]
              linear_combination -(Polynomial.C (β : ℂ) * V.map Complex.ofRealHom) * hI2
      have hmul : Polynomial.C w * polyConj p = Polynomial.C w * (Polynomial.C ω * p) := by
        rw [h1, ← mul_assoc, ← Polynomial.C_mul]
        congr 2; unfold ω; field_simp
      exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hw_ne) hmul
    refine hfrom_poly (c * ω) (by rw [norm_mul, hc_norm, hω_norm, mul_one]) ?_
    have hfp' : f = H * p := hfp
    have hgq' : g = H * q := hgq
    rw [hgq', hq_eq, hcp_eq, hfp', map_mul]; ring
  · -- Linearly independent => derive False via Section 6!
    exfalso
    have hind : ∀ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) → Polynomial.C α * U + Polynomial.C β * V ≠ 0 := by
      intro α β hab h0; exact hdep ⟨α, β, hab, h0⟩
    have hcop_UV : IsCoprime (U.map Complex.ofRealHom) (V.map Complex.ofRealHom) := by
      rcases hcop_pq with ⟨a, b, hab⟩
      rw [hq_eq] at hab
      refine ⟨a + b * Polynomial.C c, Polynomial.C Complex.I * (a - b * Polynomial.C c), ?_⟩
      have hp_eq : p = U.map Complex.ofRealHom + Polynomial.C Complex.I * V.map Complex.ofRealHom :=
        eq_rePoly_add_I_imPoly p
      have hcp_eq : polyConj p =
          U.map Complex.ofRealHom - Polynomial.C Complex.I * V.map Complex.ofRealHom :=
        polyConj_eq_rePoly_sub_I_imPoly p
      rw [hcp_eq, hp_eq] at hab
      linear_combination hab
    have hdeg_fp : H.natDegree + p.natDegree ≤ 6 := by
      rw [← Polynomial.natDegree_mul hHne hpne, ← hfp]
      exact vecToPoly_natDegree_le x
    have hUdeg : U.natDegree + H.natDegree ≤ 6 := by
      have : U.natDegree ≤ p.natDegree := rePoly_natDegree_le p; omega
    have hVdeg : V.natDegree + H.natDegree ≤ 6 := by
      have : V.natDegree ≤ p.natDegree := imPoly_natDegree_le p; omega
    have hU6 : U.natDegree ≤ 6 := by omega
    have hV6 : V.natDegree ≤ 6 := by omega
    have hpt_dich : ∀ r : Fin 23, H.eval (pts23C7 r) = 0 ∨
        (U.map Complex.ofRealHom).eval (pts23C7 r) *
            (V.map Complex.ofRealHom).eval (star (pts23C7 r)) =
          (U.map Complex.ofRealHom).eval (star (pts23C7 r)) *
            (V.map Complex.ofRealHom).eval (pts23C7 r) := by
      intro r
      have heq := hpt r
      have hfp' : f = H * p := hfp
      have hgq' : g = H * (Polynomial.C c * polyConj p) := by rw [hgq, hq_eq]
      rw [hfp', hgq'] at heq
      simp only [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, hc_norm, one_mul, mul_pow] at heq
      by_cases hHr : H.eval (pts23C7 r) = 0
      · exact Or.inl hHr
      · right
        have hHsq : ‖H.eval (pts23C7 r)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hHr)
        have hp_eq : ‖p.eval (pts23C7 r)‖ ^ 2 = ‖(polyConj p).eval (pts23C7 r)‖ ^ 2 :=
          mul_left_cancel₀ hHsq heq
        exact (norm_sq_p_eq_iff_wronskian p (pts23C7 r)).mp hp_eq
    have hray : ∀ s ∈ rtsList, H.eval ((s : ℂ) * zetaC) = 0 ∨
        (wZetaTilde (fun j => U.coeff j.val) (fun j => V.coeff j.val)).eval s = 0 := by
      have hray_pt : ∀ (r : Fin 23) (s : ℝ), s ≠ 0 → pts23C7 r = (s : ℂ) * zetaC →
          H.eval ((s : ℂ) * zetaC) = 0 ∨
            (wZetaTilde (fun j => U.coeff j.val) (fun j => V.coeff j.val)).eval s = 0 := by
        intro r s hs0 hpr
        rcases hpt_dich r with hH0 | hwr
        · exact Or.inl (hpr ▸ hH0)
        · right
          rw [hpr] at hwr
          have hst : star ((s : ℂ) * zetaC) = (s : ℂ) * star zetaC := by
            rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, mul_comm]
          rw [hst] at hwr
          have h0 : (U.map Complex.ofRealHom).eval ((s : ℂ) * zetaC) *
                (V.map Complex.ofRealHom).eval ((s : ℂ) * star zetaC) -
              (U.map Complex.ofRealHom).eval ((s : ℂ) * star zetaC) *
                (V.map Complex.ofRealHom).eval ((s : ℂ) * zetaC) = 0 := sub_eq_zero.mpr hwr
          rw [wronskian_zeta_eq U V hU6 hV6 s] at h0
          have h2I : (2 : ℂ) * Complex.I ≠ 0 := by
            intro hc; have := congrArg Complex.im hc; norm_num at this
          have hR0 : s * (wZetaTilde (fun j => U.coeff j.val)
              (fun j => V.coeff j.val)).eval s = 0 :=
            Complex.ofReal_injective ((mul_eq_zero.mp h0).resolve_left h2I)
          exact (mul_eq_zero.mp hR0).resolve_left hs0
      intro s hs
      unfold rtsList at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hray_pt 13 (-6) (by norm_num) (by simp [pts23C7, zetaC]; ring)
      · exact hray_pt 14 (-5) (by norm_num) (by simp [pts23C7, zetaC]; ring)
      · exact hray_pt 15 (-4) (by norm_num) (by simp [pts23C7, zetaC]; ring)
      · exact hray_pt 16 (-3) (by norm_num) (by simp [pts23C7, zetaC]; ring)
      · exact hray_pt 17 (-2) (by norm_num) (by simp [pts23C7, zetaC]; ring)
      · exact hray_pt 18 (-1) (by norm_num) (by simp [pts23C7, zetaC])
      · exact hray_pt 19 1 (by norm_num) (by simp [pts23C7, zetaC])
      · exact hray_pt 20 2 (by norm_num) (by simp [pts23C7, zetaC]; ring)
      · exact hray_pt 21 4 (by norm_num) (by simp [pts23C7, zetaC]; ring)
    have himag : H.eval (2 * Complex.I) = 0 ∨
        wImag (fun j => U.coeff j.val) (fun j => V.coeff j.val) = 0 := by
      have hp22 : pts23C7 22 = 2 * Complex.I := by simp [pts23C7]
      rcases hpt_dich 22 with hH0 | hwr
      · exact Or.inl (hp22 ▸ hH0)
      · right
        rw [hp22] at hwr
        have hst : star (2 * Complex.I) = -(2 * Complex.I) := by
          rw [Complex.star_def]; simp [Complex.conj_I, map_ofNat]
        rw [hst] at hwr
        have h0 : (U.map Complex.ofRealHom).eval (2 * Complex.I) *
              (V.map Complex.ofRealHom).eval (-(2 * Complex.I)) -
            (U.map Complex.ofRealHom).eval (-(2 * Complex.I)) *
              (V.map Complex.ofRealHom).eval (2 * Complex.I) = 0 := sub_eq_zero.mpr hwr
        rw [wronskian_imag_eq U V hU6 hV6] at h0
        have h2I : (2 : ℂ) * Complex.I ≠ 0 := by
          intro hc; have := congrArg Complex.im hc; norm_num at this
        exact Complex.ofReal_injective ((mul_eq_zero.mp h0).resolve_left h2I)
    exact no_indep_coprime_solution H hHne U V hUdeg hVdeg hcop_UV hind hray himag

/-- **Existence Theorem (`m_ℂ(7) ≤ 23 < 24 = 4 · 7 - 4`):** There exists a phase-retrievable
frame of `23` vectors in `ℂ⁷`. -/
theorem exists_phase_retrievable_frame_23_C7 : ∃ Φ : Fin 23 → C7, IsPhaseRetrievable7 Φ :=
  ⟨vec23C7, phase_retrieval_23_vectors_C7⟩

/-- **Quantum Pure-State Tomography Corollary:** The `23` rank-one projectors `|v_r⟩⟨v_r|` of
`vec23C7` are pure-state informationally complete in `ℂ⁷` (`23 < 4d - 4 = 24`). -/
theorem pure_state_ic_23_C7 : IsPureStateIC7 vec23C7 := by
  intro x y hmeas
  obtain ⟨θ, hθ, hy⟩ := phase_retrieval_23_vectors_C7 x y hmeas
  funext j k
  unfold outer7
  rw [hy, star_mul']
  dsimp only
  have hθ1 : θ * star θ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hθ]; simp
  symm
  calc θ * x j * (star θ * star (x k))
      = (θ * star θ) * (x j * star (x k)) := by ring
    _ = x j * star (x k) := by rw [hθ1, one_mul]

/-- **Capstone:** Bundled summary asserting that `vec23C7 : Fin 23 → ℂ⁷` is both
phase-retrievable and pure-state informationally complete with `23 < 4 · 7 - 4`. -/
theorem phase_retrieval_23_C7_capstone :
    IsPhaseRetrievable7 vec23C7 ∧ IsPureStateIC7 vec23C7 ∧ 23 < 4 * 7 - 4 :=
  ⟨phase_retrieval_23_vectors_C7, pure_state_ic_23_C7, by omega⟩

end PhaseRetrieval23C7.PhaseRetrieval23C7
