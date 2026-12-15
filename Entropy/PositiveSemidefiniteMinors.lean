/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

namespace Entropy
noncomputable section
open Matrix Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Evaluation of the principal-minor generating polynomial. -/
theorem det_one_add_X_eval (A : Matrix ι ι ℝ) (t : ℝ) :
    (det (1+(X : ℝ[X]) • A.map C)).eval t = det (1+t • A) := by
  change (Polynomial.evalRingHom t) (det _) = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  change Polynomial.eval t ((1+(X : ℝ[X]) • A.map C) i j) = (1+t • A) i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C]
  by_cases h : i = j
  · subst j
    simp only [Matrix.one_apply_eq, Polynomial.eval_one]
  · simp only [Matrix.one_apply_ne h, Polynomial.eval_zero]

/-- Nonnegative coefficients and a positive constant term give strict
 positivity on the nonnegative half-line. -/
theorem polynomial_eval_pos_of_coeff_nonneg (p : ℝ[X])
    (hp : ∀ k, 0≤p.coeff k) (h0 : 0<p.coeff 0) {t : ℝ} (ht : 0≤t) : 0<p.eval t := by
  rw [Polynomial.eval_eq_sum]
  have hm : 0 ∈ p.support := Polynomial.mem_support_iff.mpr h0.ne'
  have h := Finset.single_le_sum (s := p.support) (a := 0)
    (fun k _ => mul_nonneg (hp k) (pow_nonneg ht k)) hm
  simp only [pow_zero,mul_one] at h
  exact h0.trans_le h

/-- Nonnegative principal minors force positive `det(I+tA)` for every t≥0. -/
theorem det_one_add_pos_of_principal_minors (A : Matrix ι ι ℝ)
    (hA : ∀ S : Finset ι, 0≤(A.submatrix (fun i : S => i.val) (fun i : S => i.val)).det)
    {t : ℝ} (ht : 0≤t) : 0<(1+t • A).det := by
  rw [← det_one_add_X_eval]
  apply polynomial_eval_pos_of_coeff_nonneg
  · intro k
    rw [coeff_det_one_add_X_smul_eq_sum_minors]
    exact Finset.sum_nonneg (fun S _ => hA S)
  · have he := det_one_add_X_eval A 0
    have hc : (det (1+(X : ℝ[X]) • A.map C)).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simpa using he
    rw [hc]
    norm_num
  · exact ht

/-- The complete principal-minor criterion for a real positive semidefinite
 matrix. Symmetry and every principal minor are explicit. -/
theorem posSemidef_iff_principal_minors (A : Matrix ι ι ℝ) :
    A.PosSemidef ↔ A.IsHermitian ∧
      ∀ S : Finset ι, 0≤(A.submatrix (fun i : S => i.val) (fun i : S => i.val)).det := by
  constructor
  · intro hA
    exact ⟨hA.isHermitian,fun S => (hA.submatrix (fun i : S => i.val)).det_nonneg⟩
  · rintro ⟨hH,hminor⟩
    apply hH.posSemidef_iff_eigenvalues_nonneg.mpr
    intro i
    change 0 ≤ hH.eigenvalues i
    by_contra hn
    have heigenneg : hH.eigenvalues i < 0 := lt_of_not_ge hn
    let t : ℝ := -1/hH.eigenvalues i
    have ht : 0<t := div_pos_of_neg_of_neg (by norm_num) heigenneg
    have htmul : 1+t*hH.eigenvalues i = 0 := by
      dsimp [t]
      field_simp [heigenneg.ne]
      ring
    have hdet := det_one_add_pos_of_principal_minors A hminor ht.le
    have hu : IsUnit (1+t • A) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet.ne')
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hu
    have hvec : (1+t • A) *ᵥ ⇑(hH.eigenvectorBasis i) = 0 := by
      rw [Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,hH.mulVec_eigenvectorBasis,
        smul_smul]
      have h := congrArg (fun r : ℝ => r • ⇑(hH.eigenvectorBasis i)) htmul
      simpa only [add_smul,one_smul,zero_smul] using h
    have hz : ⇑(hH.eigenvectorBasis i) = (0 : ι → ℝ) :=
      hinj (hvec.trans (Matrix.mulVec_zero _).symm)
    have hnorm := hH.eigenvectorBasis.orthonormal.1 i
    have hz' : hH.eigenvectorBasis i = 0 := by
      apply PiLp.ext
      exact congrFun hz
    simp [hz'] at hnorm

end
end Entropy
