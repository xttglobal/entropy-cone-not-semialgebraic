/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic

/-! Explicit degree estimates for a single coordinate's derivative resultant.
The estimates concern polynomial degree, not Boolean syntax size. -/
noncomputable section
open MvPolynomial
namespace DiscreteEntropy.ProjectionBoundary

theorem determinant_totalDegree_le {n : ℕ} {I : Type*} [Fintype I]
    [DecidableEq I] (A : Matrix I I (MvPolynomial (Fin n) ℝ)) (D : ℕ)
    (hA : ∀ i j, (A i j).totalDegree ≤ D) :
    A.det.totalDegree ≤ Fintype.card I * D := by
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro σ _
  simp only [Units.smul_def]
  apply (totalDegree_smul_le _ _).trans
  apply (totalDegree_finsetProd _ _).trans
  calc
    ∑ i : I, (A (σ i) i).totalDegree ≤ ∑ _i : I, D :=
      Finset.sum_le_sum (fun i _ => hA (σ i) i)
    _ = Fintype.card I * D := by simp

theorem resultant_totalDegree_le {k : ℕ}
    (f g : Polynomial (MvPolynomial (Fin k) ℝ)) (m n D : ℕ)
    (hf : ∀ i, (f.coeff i).totalDegree ≤ D)
    (hg : ∀ i, (g.coeff i).totalDegree ≤ D) :
    (f.resultant g m n).totalDegree ≤ (m + n) * D := by
  unfold Polynomial.resultant
  apply (determinant_totalDegree_le _ D ?_).trans (by simp)
  intro i j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hg _
    · simp
  · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hf _
    · simp

theorem coefficient_finSucc_degree_le {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) ℝ) (i : ℕ) :
    ((finSuccEquiv ℝ n P).coeff i).totalDegree ≤ P.totalDegree := by
  by_cases h : (finSuccEquiv ℝ n P).coeff i = 0
  · simp [h]
  · exact (Nat.le_add_right _ i).trans (totalDegree_coeff_finSuccEquiv_add_le P i h)

theorem coefficient_derivative_degree_le {n : ℕ}
    (f : Polynomial (MvPolynomial (Fin n) ℝ)) (D : ℕ)
    (hf : ∀ i, (f.coeff i).totalDegree ≤ D) (i : ℕ) :
    (f.derivative.coeff i).totalDegree ≤ D := by
  rw [Polynomial.coeff_derivative,
    ← Nat.cast_add_one,
    ← map_natCast (MvPolynomial.C : ℝ →+* MvPolynomial (Fin n) ℝ) (i + 1)]
  exact (totalDegree_mul _ _).trans
    (by simpa only [totalDegree_C, Nat.add_zero] using hf (i + 1))

theorem derivative_resultant_degree_le {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) ℝ) :
    ((finSuccEquiv ℝ n P).resultant (finSuccEquiv ℝ n P).derivative).totalDegree ≤
      2 * P.totalDegree ^ 2 := by
  let f := finSuccEquiv ℝ n P
  have hn : f.natDegree ≤ P.totalDegree := by
    simpa only [f, natDegree_finSuccEquiv] using degreeOf_le_totalDegree P 0
  have hd : f.derivative.natDegree ≤ P.totalDegree :=
    (Polynomial.natDegree_derivative_le f).trans ((Nat.sub_le _ _).trans hn)
  apply (resultant_totalDegree_le f f.derivative _ _ P.totalDegree
    (coefficient_finSucc_degree_le P)
    (coefficient_derivative_degree_le f P.totalDegree (coefficient_finSucc_degree_le P))).trans
  nlinarith

/-- The original degree bounds give a Bezout identity even if specialization
lowers degrees. A common specialized root therefore kills the resultant. -/
theorem resultant_specialization_zero {R : Type*} [CommRing R]
    (f g : Polynomial R) (φ : R →+* ℝ) (y : ℝ)
    (hn : f.natDegree ≠ 0 ∨ g.natDegree ≠ 0)
    (hf : f.eval₂ φ y = 0) (hg : g.eval₂ φ y = 0) :
    φ (f.resultant g) = 0 := by
  obtain ⟨a, b, _, _, he⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl hn
  have hv := congrArg (Polynomial.eval₂RingHom φ y) he
  simpa only [map_add, map_mul, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_C, hf, hg, zero_mul, zero_add] using hv.symm

end DiscreteEntropy.ProjectionBoundary
