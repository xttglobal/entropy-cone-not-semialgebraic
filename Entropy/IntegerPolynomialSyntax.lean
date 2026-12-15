/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

namespace Entropy

/-- Finite executable syntax, with integer constants and natural exponents.
No real-valued operations or noncomputable polynomial instances occur here. -/
inductive IntegerPolynomialSyntax (σ : Type) where
  | constant : ℤ → IntegerPolynomialSyntax σ
  | var : σ → IntegerPolynomialSyntax σ
  | add : IntegerPolynomialSyntax σ → IntegerPolynomialSyntax σ → IntegerPolynomialSyntax σ
  | mul : IntegerPolynomialSyntax σ → IntegerPolynomialSyntax σ → IntegerPolynomialSyntax σ
  | neg : IntegerPolynomialSyntax σ → IntegerPolynomialSyntax σ
  | pow : IntegerPolynomialSyntax σ → ℕ → IntegerPolynomialSyntax σ

namespace IntegerPolynomialSyntax
variable {σ : Type}

def sumList (xs : List (IntegerPolynomialSyntax σ)) : IntegerPolynomialSyntax σ :=
  xs.foldr .add (.constant 0)

def prodList (xs : List (IntegerPolynomialSyntax σ)) : IntegerPolynomialSyntax σ :=
  xs.foldr .mul (.constant 1)

def sumFin {n : ℕ} (f : Fin n → IntegerPolynomialSyntax σ) : IntegerPolynomialSyntax σ :=
  sumList (List.ofFn f)

def prodFin {n : ℕ} (f : Fin n → IntegerPolynomialSyntax σ) : IntegerPolynomialSyntax σ :=
  prodList (List.ofFn f)

/-- Recursive Laplace expansion avoids any need to choose an ordering of
permutations or use a noncomputable polynomial ring. -/
def determinant : (n : ℕ) → (Fin n → Fin n → IntegerPolynomialSyntax σ) → IntegerPolynomialSyntax σ
  | 0, _ => .constant 1
  | n+1, A => sumFin (fun j : Fin (n+1) =>
      .mul (.mul (.constant ((-1 : ℤ)^j.val)) (A 0 j))
        (determinant n (fun i k => A i.succ (j.succAbove k))))

noncomputable section
open MvPolynomial

def polynomial : IntegerPolynomialSyntax σ → MvPolynomial σ ℤ
  | .constant a => C a
  | .var i => X i
  | .add p q => polynomial p + polynomial q
  | .mul p q => polynomial p * polynomial q
  | .neg p => -polynomial p
  | .pow p k => polynomial p ^ k

theorem polynomial_sumList (xs : List (IntegerPolynomialSyntax σ)) :
    polynomial (sumList xs) = (xs.map polynomial).sum := by
  induction xs with
  | nil => simp [sumList,polynomial]
  | cons x xs ih => simpa [sumList,polynomial] using congrArg (fun y => polynomial x+y) ih

theorem polynomial_prodList (xs : List (IntegerPolynomialSyntax σ)) :
    polynomial (prodList xs) = (xs.map polynomial).prod := by
  induction xs with
  | nil => simp [prodList,polynomial]
  | cons x xs ih => simpa [prodList,polynomial] using congrArg (fun y => polynomial x*y) ih

theorem polynomial_sumFin {n : ℕ} (f : Fin n → IntegerPolynomialSyntax σ) :
    polynomial (sumFin f) = ∑ i, polynomial (f i) := by
  simp [sumFin,polynomial_sumList,List.map_ofFn,List.sum_ofFn]

theorem polynomial_prodFin {n : ℕ} (f : Fin n → IntegerPolynomialSyntax σ) :
    polynomial (prodFin f) = ∏ i, polynomial (f i) := by
  simp [prodFin,polynomial_prodList,List.map_ofFn,List.prod_ofFn]

theorem polynomial_determinant (n : ℕ) (A : Fin n → Fin n → IntegerPolynomialSyntax σ) :
    polynomial (determinant n A) = Matrix.det (fun i j => polynomial (A i j)) := by
  induction n with
  | zero => simp [determinant,polynomial]
  | succ n ih =>
    rw [determinant,polynomial_sumFin,Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    simp only [polynomial,ih,map_pow,map_neg,map_one,Matrix.submatrix]
    rfl

end
end IntegerPolynomialSyntax
end Entropy
