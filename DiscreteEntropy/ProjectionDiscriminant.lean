/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic

/-! Algebra for a degree-controlled projection of an open set's boundary.
This module does not assert the topological projection theorem. -/
noncomputable section
open Polynomial
open scoped nonZeroDivisors
namespace DiscreteEntropy.ProjectionBoundary

/-- Clearing denominators transfers squarefreeness to the fraction field.
Base-ring factors may become units; this does not create repeated factors. -/
theorem squarefree_fraction_map {R K : Type*} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] [Field K] [Algebra R K] [IsFractionRing R K]
    {f : R[X]} (hf : Squarefree f) : Squarefree (f.map (algebraMap R K)) := by
  intro g hg
  have hinj := IsFractionRing.injective R K
  have hmap : f.map (algebraMap R K) ≠ 0 := by
    intro h
    apply hf.ne_zero
    exact Polynomial.map_injective _ hinj (by simpa using h)
  have hg0 : g ≠ 0 := by
    rintro rfl
    simpa using (ne_zero_of_dvd_ne_zero hmap hg)
  let a := IsLocalization.integerNormalization R⁰ g
  obtain ⟨c, hc, he⟩ := IsLocalization.integerNormalization_spec R⁰ g
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at he
  have hc0 : algebraMap R K c ≠ 0 := by
    exact (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero hc)
  have ha : a.map (algebraMap R K) ∣ g := by
    change (IsLocalization.integerNormalization R⁰ g).map (algebraMap R K) ∣ g
    rw [he]
    exact (associated_unit_mul_left g _ (Polynomial.isUnit_C.mpr hc0.isUnit)).dvd
  have hap : a.primPart.map (algebraMap R K) ∣ g :=
    (map_dvd (Polynomial.mapRingHom (algebraMap R K)) a.primPart_dvd).trans ha
  have hd : a.primPart * a.primPart ∣ f := by
    apply (a.isPrimitive_primPart.mul a.isPrimitive_primPart).dvd_of_fraction_map_dvd_fraction_map (K := K)
    simpa only [Polynomial.map_mul] using (mul_dvd_mul hap hap).trans hg
  exact Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart hg0 (hf _ hd)

/-- A squarefree characteristic-zero polynomial has a nonzero derivative
resultant already over its coefficient domain. -/
theorem squarefree_derivative_resultant_ne_zero {R K : Type*}
    [CommRing R] [IsDomain R] [NormalizedGCDMonoid R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    (f : R[X]) (hf : Squarefree f) : f.resultant f.derivative ≠ 0 := by
  have hinj := IsFractionRing.injective R K
  have hs : (f.map (algebraMap R K)).Separable :=
    PerfectField.separable_iff_squarefree.mpr (squarefree_fraction_map hf)
  have hn := Polynomial.resultant_ne_zero _ _ hs
  intro hz
  apply hn
  rw [Polynomial.derivative_map,
    Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.resultant_map_map, hz, map_zero]

theorem squarefree_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {q : R} (hq : Squarefree q) : Squarefree (e q) := by
  intro r hr
  have hd := map_dvd e.symm.toRingHom hr
  have hu : IsUnit (e.symm r) := hq _ (by simpa using hd)
  simpa using hu.map e.toRingHom

/-- Removing multiplicities preserves the real zero set without increasing
the total degree. No coefficient normalization or rationality is imposed. -/
theorem exists_squarefree_boundary_polynomial {n : ℕ}
    (P : MvPolynomial (Fin n) ℝ) (hP : P ≠ 0) :
    ∃ Q : MvPolynomial (Fin n) ℝ, Q ≠ 0 ∧ Squarefree Q ∧
      Q.totalDegree ≤ P.totalDegree ∧
      ∀ x, MvPolynomial.eval x Q = 0 ↔ MvPolynomial.eval x P = 0 := by
  obtain ⟨Q, m, hs, hQP, hPQ⟩ := exists_squarefree_dvd_pow_of_ne_zero hP
  refine ⟨Q, hs.ne_zero, hs, MvPolynomial.totalDegree_le_of_dvd_of_isDomain hQP hP, ?_⟩
  intro x
  constructor
  · intro h
    obtain ⟨A, rfl⟩ := hQP
    simp [h]
  · intro h
    have hd := map_dvd (MvPolynomial.eval x) hPQ
    rw [h, map_pow, zero_dvd_iff] at hd
    exact eq_zero_of_pow_eq_zero hd

end DiscreteEntropy.ProjectionBoundary
