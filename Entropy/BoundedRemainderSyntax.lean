/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Entropy.BoundedPolynomialSyntax

namespace Entropy.BoundedPolynomialSyntax
open Polynomial
variable {σ : Type} {D : ℕ}

/-- The coefficient of `q * (C a * X^j)`. All indices here are static integers. -/
def shiftedCoefficient (q : BoundedPolynomialSyntax σ D) (a : RationalExpressionSyntax σ)
    (j i : ℕ) : RationalExpressionSyntax σ :=
  if j ≤ i then .mul (coefficient q (i - j)) a else .constant 0

theorem shiftedCoefficient_correct (q : BoundedPolynomialSyntax σ D)
    (a : RationalExpressionSyntax σ) (j i : ℕ) (x : σ → ℝ) :
    (shiftedCoefficient q a j i).eval x =
      (real q x * (C (a.eval x) * X ^ j)).coeff i := by
  rw [← mul_assoc, coeff_mul_X_pow']
  by_cases h : j ≤ i
  · simp [shiftedCoefficient, h, RationalExpressionSyntax.eval, coeff_mul_C, real_coeff]
  · simp [shiftedCoefficient, h, RationalExpressionSyntax.eval]

def degreeGap (p q : BoundedPolynomialSyntax σ D) : RationalExpressionSyntax σ :=
  .add (degree p) (.neg (degree q))

theorem degreeGap_correct (p q : BoundedPolynomialSyntax σ D) (x : σ → ℝ)
    (h : (real q x).natDegree ≤ (real p x).natDegree) :
    (degreeGap p q).eval x = ((real p x).natDegree - (real q x).natDegree : ℕ) := by
  simp only [degreeGap, RationalExpressionSyntax.eval, degree_correct]
  rw [Nat.cast_sub h]
  rfl

/-- One long-division subtraction, using a finite lookup of the degree difference. -/
def divisionStep (p q : BoundedPolynomialSyntax σ D) : BoundedPolynomialSyntax σ D :=
  fun i => .add (p i) (.neg (.selectNat (degreeGap p q)
    (fun j => shiftedCoefficient q (leading p) j i.val) D))

theorem divisionStep_degree (p q : ℝ[X]) (hp : p.natDegree ≤ D)
    (h : q.natDegree ≤ p.natDegree) :
    (SPLP.RealElimination.divisionStep p q).natDegree ≤ D := by
  apply (natDegree_sub_le _ _).trans
  apply max_le hp
  apply natDegree_mul_le.trans
  calc
    q.natDegree + (C p.leadingCoeff * X ^ (p.natDegree - q.natDegree)).natDegree
        ≤ q.natDegree + (p.natDegree - q.natDegree) :=
      Nat.add_le_add_left (natDegree_C_mul_X_pow_le _ _) _
    _ = p.natDegree := Nat.add_sub_of_le h
    _ ≤ D := hp

theorem divisionStep_correct (p q : BoundedPolynomialSyntax σ D) (x : σ → ℝ)
    (h : (real q x).natDegree ≤ (real p x).natDegree) :
    real (divisionStep p q) x = SPLP.RealElimination.divisionStep (real p x) (real q x) := by
  apply real_eq_of_coeff _ _ _ (divisionStep_degree _ _ (real_degree p x) h)
  intro i
  simp only [divisionStep, RationalExpressionSyntax.eval]
  rw [RationalExpressionSyntax.eval_selectNat _ _ _ D
    ((real p x).natDegree - (real q x).natDegree)
    ((Nat.sub_le _ _).trans (real_degree p x)) (degreeGap_correct p q x h),
    shiftedCoefficient_correct, leading_correct]
  rw [SPLP.RealElimination.divisionStep, coeff_sub, real_coeff_fin, sub_eq_add_neg]

/-- Fixed coefficient storage, fixed fuel, and only explicit arithmetic sign branches. -/
def monicRemainderFuel : ℕ → BoundedPolynomialSyntax σ D →
    BoundedPolynomialSyntax σ D → BoundedPolynomialSyntax σ D
  | 0, p, _ => p
  | n + 1, p, q => chooseZero (leading p) p
      (choosePositive (degreeGap q p) p (monicRemainderFuel n (divisionStep p q) q))

theorem monicRemainderFuel_correct (n : ℕ) (p q : BoundedPolynomialSyntax σ D)
    (x : σ → ℝ) : real (monicRemainderFuel n p q) x =
      SPLP.RealElimination.monicRemainderFuel n (real p x) (real q x) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [monicRemainderFuel, chooseZero_correct, leading_correct]
    by_cases hp : real p x = 0
    · simp [hp]
    · rw [if_neg (leadingCoeff_ne_zero.mpr hp), choosePositive_correct]
      have hg : 0 < (degreeGap q p).eval x ↔ (real p x).natDegree < (real q x).natDegree := by
        simp only [degreeGap, RationalExpressionSyntax.eval, degree_correct]
        rw [← sub_eq_add_neg, sub_pos, Nat.cast_lt]
      by_cases hq : (real q x).natDegree ≤ (real p x).natDegree
      · rw [if_neg (fun h => (not_lt_of_ge hq) (hg.mp h)), ih, divisionStep_correct p q x hq]
        rw [SPLP.RealElimination.monicRemainderFuel, if_pos ⟨hp, hq⟩]
      · rw [if_pos (hg.mpr (lt_of_not_ge hq)), SPLP.RealElimination.monicRemainderFuel,
          if_neg (fun h => hq h.2)]

def normalize (q : BoundedPolynomialSyntax σ D) : BoundedPolynomialSyntax σ D :=
  scale q (.inv (leading q))

theorem normalize_correct (q : BoundedPolynomialSyntax σ D) (x : σ → ℝ) :
    real (normalize q) x = real q x * C (real q x).leadingCoeff⁻¹ := by
  simp only [normalize, scale_correct, RationalExpressionSyntax.eval, leading_correct]

def remainder (p q : BoundedPolynomialSyntax σ D) : BoundedPolynomialSyntax σ D :=
  chooseZero (leading q) p (monicRemainderFuel (D + 1) p (normalize q))

/-- Executable coefficient programs compute the literal field remainder at every
real assignment, including zero divisors, constants, and degree drops. -/
theorem remainder_correct (p q : BoundedPolynomialSyntax σ D) (x : σ → ℝ) :
    real (remainder p q) x = real p x % real q x := by
  simp only [remainder, chooseZero_correct, leading_correct, leadingCoeff_eq_zero,
    monicRemainderFuel_correct, normalize_correct]
  exact (SPLP.RealElimination.remainder_eq_normalized_fuel D _ _ (real_degree p x)).symm

/-- Any remainder coefficient can therefore be tested by an integer-polynomial
Boolean formula in the parameters, without a polynomial division oracle. -/
def remainderCoefficientZero (p q : BoundedPolynomialSyntax σ D) (i : ℕ) :
    PolynomialBooleanSyntax σ := (coefficient (remainder p q) i).zeroFormula

theorem remainderCoefficientZero_correct (p q : BoundedPolynomialSyntax σ D)
    (i : ℕ) (x : σ → ℝ) :
    (remainderCoefficientZero p q i).eval x = true ↔ (real p x % real q x).coeff i = 0 := by
  rw [remainderCoefficientZero, RationalExpressionSyntax.zeroFormula_correct,
    ← real_coeff, remainder_correct]

end Entropy.BoundedPolynomialSyntax
