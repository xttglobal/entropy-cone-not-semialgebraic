/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Entropy.PositiveSemidefiniteMinors
import Entropy.SemialgebraicBridge

namespace Entropy
noncomputable section
open Matrix MvPolynomial Set

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Finite intersections preserve the Boolean polynomial definition. -/
theorem IsSemialgebraic.iInter {κ : Type*} [Finite κ]
    (S : κ → Set (Fin n → ℝ)) (hS : ∀ i, IsSemialgebraic (S i)) :
    IsSemialgebraic (⋂ i, S i) :=
  isSemialgebraic_iff_foundation.mpr
    (Foundations.Geometry.IsSemialgebraic.iInter S
      (fun i => isSemialgebraic_iff_foundation.mp (hS i)))

/-- Evaluation of a matrix polynomial commutes with its determinant. -/
theorem eval_matrix_det (A : Matrix ι ι (MvPolynomial (Fin n) ℝ)) (x : Fin n → ℝ) :
    eval x A.det = Matrix.det (fun i j => eval x (A i j)) := by
  exact (eval x).map_det A

omit [DecidableEq ι] in
/-- Symmetry of a polynomial matrix is a finite list of polynomial equalities. -/
theorem isSemialgebraic_matrix_hermitian
    (A : Matrix ι ι (MvPolynomial (Fin n) ℝ)) :
    IsSemialgebraic {x | Matrix.IsHermitian (fun i j => eval x (A i j))} := by
  have h := IsSemialgebraic.iInter (fun i : ι =>
    ⋂ j : ι, {x : Fin n → ℝ | eval x (A j i - A i j) = 0})
    (fun i => IsSemialgebraic.iInter _ (fun j => .zero (A j i - A i j)))
  convert h using 1
  ext x
  simp only [mem_setOf_eq,mem_iInter,Matrix.IsHermitian.ext_iff,star_trivial,
    eval_sub,sub_eq_zero]

/-- Every positive-semidefinite polynomial matrix inequality is semialgebraic,
 with all real coefficients allowed and with no symmetry assumption on the pencil. -/
theorem isSemialgebraic_matrix_posSemidef
    (A : Matrix ι ι (MvPolynomial (Fin n) ℝ)) :
    IsSemialgebraic {x | Matrix.PosSemidef (fun i j => eval x (A i j))} := by
  have hminor : IsSemialgebraic (⋂ S : Finset ι,
      {x : Fin n → ℝ | 0 ≤ eval x (A.submatrix (fun i : S => i.val)
        (fun i : S => i.val)).det}) :=
    IsSemialgebraic.iInter _ (fun S => isSemialgebraic_nonnegative _)
  have h := (isSemialgebraic_matrix_hermitian A).inter hminor
  convert h using 1
  ext x
  simp only [mem_setOf_eq,mem_inter_iff,mem_iInter,posSemidef_iff_principal_minors,
    eval_matrix_det]
  rfl

/-- A real affine matrix pencil, including an arbitrary constant term. -/
def matrixPencil (A₀ : Matrix ι ι ℝ) (A : Fin n → Matrix ι ι ℝ)
    (x : Fin n → ℝ) : Matrix ι ι ℝ := A₀ + ∑ i, x i • A i

/-- The spectrahedron defined by the actual affine matrix pencil. -/
def spectrahedron (A₀ : Matrix ι ι ℝ) (A : Fin n → Matrix ι ι ℝ) :
    Set (Fin n → ℝ) := {x | (matrixPencil A₀ A x).PosSemidef}

/-- Every finite real spectrahedron has a Boolean polynomial sign description. -/
theorem spectrahedron_semialgebraic (A₀ : Matrix ι ι ℝ)
    (A : Fin n → Matrix ι ι ℝ) : IsSemialgebraic (spectrahedron A₀ A) := by
  let P : Matrix ι ι (MvPolynomial (Fin n) ℝ) :=
    fun i j => C (A₀ i j) + ∑ k, X k * C (A k i j)
  have he (x : Fin n → ℝ) : (fun i j => eval x (P i j)) = matrixPencil A₀ A x := by
    ext i j
    simp [P,matrixPencil,Matrix.sum_apply,Matrix.smul_apply]
  simpa only [spectrahedron,he] using isSemialgebraic_matrix_posSemidef P

end
end Entropy
