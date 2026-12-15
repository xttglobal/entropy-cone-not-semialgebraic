/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.AlmostEntropicNotSemialgebraic

/-! Polynomial descriptions of finite-dimensional linear maps and coordinate cubes.
These are generic interfaces used by the paper's local and all-orders corollaries. -/
noncomputable section
open scoped Classical BigOperators
open Set MvPolynomial
namespace DiscreteEntropy.PaperGeometry

def linearPolynomial {n : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) :
    MvPolynomial (Fin n) ℝ := ∑ i, C (L (Pi.single i 1)) * X i

theorem eval_linearPolynomial {n : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (x : Fin n → ℝ) : eval x (linearPolynomial L) = L x := by
  have hx : x = ∑ i, x i • Pi.single i (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  conv_rhs => rw [hx]
  simp [linearPolynomial, mul_comm]

theorem semialgebraic_linear_nonneg {n : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) :
    Entropy.IsSemialgebraic {x | 0 ≤ L x} := by
  simpa only [eval_linearPolynomial] using
    Entropy.isSemialgebraic_nonnegative (linearPolynomial L)

theorem semialgebraic_linear_level {n : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) :
    Entropy.IsSemialgebraic {x | L x = c} := by
  convert Entropy.IsSemialgebraic.zero (linearPolynomial L - C c) using 1
  ext x
  change (L x = c) ↔ eval x (linearPolynomial L - C c) = 0
  rw [map_sub, eval_linearPolynomial, eval_C, sub_eq_zero]

theorem semialgebraic_linear_image {n m : ℕ} {S : Set (Fin n → ℝ)}
    (hs : Entropy.IsSemialgebraic S) (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) :
    Entropy.IsSemialgebraic (L '' S) := by
  simpa only [eval_linearPolynomial, LinearMap.comp_apply, LinearMap.proj_apply] using
    hs.polynomial_image (fun i => linearPolynomial ((LinearMap.proj i).comp L))

theorem semialgebraic_linear_preimage {n m : ℕ} {S : Set (Fin m → ℝ)}
    (hs : Entropy.IsSemialgebraic S) (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) :
    Entropy.IsSemialgebraic (L ⁻¹' S) := by
  simpa only [eval_linearPolynomial, LinearMap.comp_apply, LinearMap.proj_apply] using
    hs.polynomial_preimage (fun i => linearPolynomial ((LinearMap.proj i).comp L))

def cube {n : ℕ} (a : Fin n → ℝ) (r : ℝ) : Set (Fin n → ℝ) :=
  Icc (fun i => a i - r) (fun i => a i + r)

theorem isCompact_cube {n : ℕ} (a : Fin n → ℝ) (r : ℝ) :
    IsCompact (cube a r) := isCompact_Icc

theorem semialgebraic_cube {n : ℕ} (a : Fin n → ℝ) (r : ℝ) :
    Entropy.IsSemialgebraic (cube a r) := by
  have h := Entropy.IsSemialgebraic.iInter
    (fun i : Fin n => {x : Fin n → ℝ | a i-r ≤ x i ∧ x i ≤ a i+r})
    (fun i => by
      have hl := Entropy.isSemialgebraic_nonnegative (X i - C (a i-r))
      have hu := Entropy.isSemialgebraic_nonnegative (C (a i+r) - X i)
      convert hl.inter hu using 1
      ext x
      simp)
  convert h using 1
  ext x
  simp only [cube, mem_Icc, Pi.le_def, mem_iInter, mem_setOf_eq]
  exact forall_and.symm

theorem exists_cube_subset {n : ℕ} {O : Set (Fin n → ℝ)}
    (hO : IsOpen O) {a : Fin n → ℝ} (ha : a ∈ O) :
    ∃ r : ℝ, 0 < r ∧ cube a r ⊆ O := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO a ha
  refine ⟨ε/2, by positivity, ?_⟩
  intro x hx
  apply hball
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i
  rw [Real.dist_eq, abs_lt]
  have hl := hx.1 i
  have hu := hx.2 i
  constructor <;> linarith

end DiscreteEntropy.PaperGeometry
