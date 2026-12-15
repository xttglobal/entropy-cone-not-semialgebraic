/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Entropy.BoundedSturmSyntax
import SPLP.RationalCriticalFamily

namespace Entropy

/-- A finite coefficient program together with its static storage bound. -/
structure PolynomialProgram (σ : Type) where
  bound : ℕ
  coefficients : BoundedPolynomialSyntax σ bound

namespace PolynomialProgram
variable {σ : Type}

noncomputable def real (p : PolynomialProgram σ) (x : σ → ℝ) : Polynomial ℝ :=
  BoundedPolynomialSyntax.real p.coefficients x

def constant (a : RationalExpressionSyntax σ) : PolynomialProgram σ :=
  ⟨0, BoundedPolynomialSyntax.constant a⟩

def add (p q : PolynomialProgram σ) : PolynomialProgram σ :=
  ⟨max p.bound q.bound, BoundedPolynomialSyntax.add
    (BoundedPolynomialSyntax.resize (max p.bound q.bound) p.coefficients)
    (BoundedPolynomialSyntax.resize (max p.bound q.bound) q.coefficients)⟩

def neg (p : PolynomialProgram σ) : PolynomialProgram σ :=
  ⟨p.bound, BoundedPolynomialSyntax.neg p.coefficients⟩

def mul (p q : PolynomialProgram σ) : PolynomialProgram σ :=
  ⟨p.bound + q.bound, BoundedPolynomialSyntax.mul p.coefficients q.coefficients⟩

def pow (p : PolynomialProgram σ) (n : ℕ) : PolynomialProgram σ :=
  ⟨p.bound * n, BoundedPolynomialSyntax.pow p.coefficients n⟩

def derivative (p : PolynomialProgram σ) : PolynomialProgram σ :=
  ⟨p.bound, BoundedPolynomialSyntax.derivative p.coefficients⟩

theorem constant_correct (a : RationalExpressionSyntax σ) (x : σ → ℝ) :
    real (constant a) x = Polynomial.C (a.eval x) :=
  BoundedPolynomialSyntax.constant_correct a x

theorem add_correct (p q : PolynomialProgram σ) (x : σ → ℝ) :
    real (add p q) x = real p x + real q x := by
  simp only [real, add, BoundedPolynomialSyntax.add_correct,
    BoundedPolynomialSyntax.resize_correct _ (Nat.le_max_left _ _),
    BoundedPolynomialSyntax.resize_correct _ (Nat.le_max_right _ _)]

theorem neg_correct (p : PolynomialProgram σ) (x : σ → ℝ) :
    real (neg p) x = -real p x := BoundedPolynomialSyntax.neg_correct p.coefficients x

theorem mul_correct (p q : PolynomialProgram σ) (x : σ → ℝ) :
    real (mul p q) x = real p x * real q x :=
  BoundedPolynomialSyntax.mul_correct p.coefficients q.coefficients x

theorem pow_correct (p : PolynomialProgram σ) (n : ℕ) (x : σ → ℝ) :
    real (pow p n) x = real p x ^ n := BoundedPolynomialSyntax.pow_correct p.coefficients n x

theorem derivative_correct (p : PolynomialProgram σ) (x : σ → ℝ) :
    real (derivative p) x = (real p x).derivative :=
  BoundedPolynomialSyntax.derivative_correct p.coefficients x

def replaceZero (p : PolynomialProgram σ) : PolynomialProgram σ :=
  ⟨p.bound, BoundedPolynomialSyntax.chooseZero (BoundedPolynomialSyntax.leading p.coefficients)
    (BoundedPolynomialSyntax.constant (.constant 1)) p.coefficients⟩

theorem replaceZero_correct (p : PolynomialProgram σ) (x : σ → ℝ) :
    real (replaceZero p) x = if real p x = 0 then 1 else real p x := by
  simp only [replaceZero, real, BoundedPolynomialSyntax.chooseZero_correct,
    BoundedPolynomialSyntax.leading_correct, Polynomial.leadingCoeff_eq_zero,
    BoundedPolynomialSyntax.constant_correct, RationalExpressionSyntax.eval,
    Rat.cast_one, Polynomial.C_1]

def productList : List (PolynomialProgram σ) → PolynomialProgram σ
  | [] => constant (.constant 1)
  | p :: ps => mul p (productList ps)

theorem productList_correct (ps : List (PolynomialProgram σ)) (x : σ → ℝ) :
    real (productList ps) x = (ps.map (fun p => real p x)).prod := by
  induction ps with
  | nil => simp [productList, constant_correct, RationalExpressionSyntax.eval]
  | cons p ps ih => simp [productList, mul_correct, ih]

def productFin {n : ℕ} (p : Fin n → PolynomialProgram σ) : PolynomialProgram σ :=
  productList (List.ofFn p)

theorem productFin_correct {n : ℕ} (p : Fin n → PolynomialProgram σ) (x : σ → ℝ) :
    real (productFin p) x = ∏ i, real (p i) x := by
  simp [productFin, productList_correct, List.map_ofFn, List.prod_ofFn]

def familyProduct {n : ℕ} (p : Fin n → PolynomialProgram σ) : PolynomialProgram σ :=
  productFin (fun i => replaceZero (p i))

theorem familyProduct_correct {n : ℕ} (p : Fin n → PolynomialProgram σ) (x : σ → ℝ) :
    real (familyProduct p) x = SPLP.RealElimination.familyProduct (fun i => real (p i) x) := by
  simp only [familyProduct, productFin_correct, replaceZero_correct,
    SPLP.RealElimination.familyProduct_eq_ite]

def critical (p : PolynomialProgram σ) : PolynomialProgram σ :=
  mul p (replaceZero (derivative p))

theorem critical_correct (p : PolynomialProgram σ) (x : σ → ℝ) :
    real (critical p) x = SPLP.RealElimination.criticalPolynomial (real p x) := by
  simp only [critical, mul_correct, replaceZero_correct, derivative_correct,
    SPLP.RealElimination.criticalPolynomial]

def exponentProduct {n : ℕ} (p : Fin n → PolynomialProgram σ) (e : Fin n → Fin 3) :
    PolynomialProgram σ := productFin (fun i => pow (p i) (e i).val)

theorem exponentProduct_correct {n : ℕ} (p : Fin n → PolynomialProgram σ)
    (e : Fin n → Fin 3) (x : σ → ℝ) : real (exponentProduct p e) x =
      SPLP.RealElimination.exponentPolynomial (fun i => real (p i) x) e := by
  simp only [exponentProduct, productFin_correct, pow_correct, SPLP.RealElimination.exponentPolynomial]

def rootQuery (H Q : PolynomialProgram σ) : RationalExpressionSyntax σ :=
  BoundedPolynomialSyntax.rootQuery H.coefficients Q.coefficients

theorem rootQuery_correct (H Q : PolynomialProgram σ) (x : σ → ℝ) :
    (rootQuery H Q).eval x = (SPLP.RealElimination.tarskiQuery (real H x) (real Q x) : ℝ) :=
  BoundedPolynomialSyntax.rootQuery_correct H.coefficients Q.coefficients x

end PolynomialProgram
end Entropy
