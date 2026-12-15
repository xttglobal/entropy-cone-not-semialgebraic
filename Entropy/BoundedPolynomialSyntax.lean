/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Entropy.RationalExpressionCompiler
import SPLP.PolynomialRemainderFuel

namespace Entropy
open Polynomial

namespace RationalExpressionSyntax
variable {σ : Type}

/-- Highest nonzero coefficient index, with the polynomial convention `deg 0 = 0`. -/
def degreeScan (c : ℕ → RationalExpressionSyntax σ) : ℕ → RationalExpressionSyntax σ
  | 0 => .constant 0
  | d + 1 => .chooseZero (c (d + 1)) (degreeScan c d) (.constant (d + 1))

def leadingScan (c : ℕ → RationalExpressionSyntax σ) : ℕ → RationalExpressionSyntax σ
  | 0 => c 0
  | d + 1 => .chooseZero (c (d + 1)) (leadingScan c d) (c (d + 1))

/-- A finite lookup by an integer-valued expression. The default is index zero. -/
def selectNat (key : RationalExpressionSyntax σ) (f : ℕ → RationalExpressionSyntax σ) :
    ℕ → RationalExpressionSyntax σ
  | 0 => f 0
  | d + 1 => .chooseZero (.add key (.neg (.constant (d + 1))))
      (f (d + 1)) (selectNat key f d)

theorem eval_selectNat (key : RationalExpressionSyntax σ) (f : ℕ → RationalExpressionSyntax σ)
    (x : σ → ℝ) (D n : ℕ) (hn : n ≤ D) (hk : eval x key = n) :
    eval x (selectNat key f D) = eval x (f n) := by
  induction D with
  | zero =>
    have : n = 0 := by omega
    subst n
    rfl
  | succ D ih =>
    by_cases h : n = D + 1
    · subst n
      simp [selectNat, eval, hk]
    · have hne : (n : ℝ) + -((D : ℝ) + 1) ≠ 0 := by
        intro he
        have : (n : ℝ) = ((D + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact h (Nat.cast_injective this)
      simpa only [selectNat, eval, hk, Rat.cast_add, Rat.cast_natCast, Rat.cast_one,
        hne, if_false] using ih (by omega)

end RationalExpressionSyntax

/-- Exactly `D+1` coefficient programs, in ascending exponent order. -/
abbrev BoundedPolynomialSyntax (σ : Type) (D : ℕ) := Fin (D + 1) → RationalExpressionSyntax σ

namespace BoundedPolynomialSyntax
variable {σ : Type} {D : ℕ}

def coefficient (p : BoundedPolynomialSyntax σ D) (i : ℕ) : RationalExpressionSyntax σ :=
  if h : i < D + 1 then p ⟨i, h⟩ else .constant 0

noncomputable def initialPolynomial (c : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => C (c 0)
  | d + 1 => initialPolynomial c d + monomial (d + 1) (c (d + 1))

theorem coeff_initialPolynomial (c : ℕ → ℝ) (d i : ℕ) :
    (initialPolynomial c d).coeff i = if i ≤ d then c i else 0 := by
  induction d with
  | zero =>
    by_cases hi : i = 0
    · subst i; simp [initialPolynomial]
    · simp [initialPolynomial, coeff_C, hi, Ne.symm hi]
  | succ d ih =>
    rw [initialPolynomial, coeff_add, ih, coeff_monomial]
    by_cases h : i = d + 1
    · subst i; simp
    · by_cases hi : i ≤ d
      · simp [hi, Ne.symm h, show i ≤ d + 1 by omega]
      · simp [hi, Ne.symm h, show ¬i ≤ d + 1 by omega]

theorem degree_initialPolynomial (c : ℕ → ℝ) (d : ℕ) :
    (initialPolynomial c d).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp [coeff_initialPolynomial, show ¬i ≤ d by omega]

theorem degree_initialPolynomial_top (c : ℕ → ℝ) (d : ℕ) (hc : c d ≠ 0) :
    (initialPolynomial c d).natDegree = d := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (degree_initialPolynomial c d)
  simpa only [coeff_initialPolynomial, le_refl, if_true] using hc

noncomputable def real (p : BoundedPolynomialSyntax σ D) (x : σ → ℝ) : ℝ[X] :=
  initialPolynomial (fun i => (coefficient p i).eval x) D

theorem coefficient_outside (p : BoundedPolynomialSyntax σ D) (i : ℕ) (hi : D < i) :
    coefficient p i = .constant 0 := by
  simp [coefficient, show ¬i < D + 1 by omega]

theorem real_coeff (p : BoundedPolynomialSyntax σ D) (x : σ → ℝ) (i : ℕ) :
    (real p x).coeff i = (coefficient p i).eval x := by
  rw [real, coeff_initialPolynomial]
  by_cases hi : i ≤ D
  · simp only [hi, if_true]
  · simp [hi, coefficient_outside p i (by omega), RationalExpressionSyntax.eval]

theorem real_coeff_fin (p : BoundedPolynomialSyntax σ D) (x : σ → ℝ) (i : Fin (D + 1)) :
    (real p x).coeff i.val = (p i).eval x := by
  simp [real_coeff, coefficient, i.isLt]

theorem real_degree (p : BoundedPolynomialSyntax σ D) (x : σ → ℝ) :
    (real p x).natDegree ≤ D := degree_initialPolynomial _ _

theorem real_eq_of_coeff (p : BoundedPolynomialSyntax σ D) (x : σ → ℝ) (q : ℝ[X])
    (hq : q.natDegree ≤ D)
    (hc : ∀ i : Fin (D + 1), (p i).eval x = q.coeff i.val) : real p x = q := by
  ext i
  by_cases hi : i < D + 1
  · exact (real_coeff_fin p x ⟨i, hi⟩).trans (hc ⟨i, hi⟩)
  · rw [coeff_eq_zero_of_natDegree_lt ((real_degree p x).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (hq.trans_lt (by omega))]

def degree (p : BoundedPolynomialSyntax σ D) : RationalExpressionSyntax σ :=
  .degreeScan (coefficient p) D

def leading (p : BoundedPolynomialSyntax σ D) : RationalExpressionSyntax σ :=
  .leadingScan (coefficient p) D

theorem degreeScan_correct (c : ℕ → RationalExpressionSyntax σ) (x : σ → ℝ) (d : ℕ) :
    (RationalExpressionSyntax.degreeScan c d).eval x =
      ((initialPolynomial (fun i => (c i).eval x) d).natDegree : ℝ) := by
  induction d with
  | zero => simp [RationalExpressionSyntax.degreeScan, RationalExpressionSyntax.eval,
      initialPolynomial]
  | succ d ih =>
    by_cases hc : (c (d + 1)).eval x = 0
    · simp [RationalExpressionSyntax.degreeScan, RationalExpressionSyntax.eval, hc,
        initialPolynomial, ih]
    · rw [RationalExpressionSyntax.degreeScan, RationalExpressionSyntax.eval, if_neg hc,
        degree_initialPolynomial_top _ _ hc]
      simp [RationalExpressionSyntax.eval]

theorem leadingScan_correct (c : ℕ → RationalExpressionSyntax σ) (x : σ → ℝ) (d : ℕ) :
    (RationalExpressionSyntax.leadingScan c d).eval x =
      (initialPolynomial (fun i => (c i).eval x) d).leadingCoeff := by
  induction d with
  | zero => simp [RationalExpressionSyntax.leadingScan, initialPolynomial]
  | succ d ih =>
    by_cases hc : (c (d + 1)).eval x = 0
    · simp [RationalExpressionSyntax.leadingScan, RationalExpressionSyntax.eval, hc,
        initialPolynomial, ih]
    · rw [RationalExpressionSyntax.leadingScan, RationalExpressionSyntax.eval, if_neg hc,
        Polynomial.leadingCoeff, degree_initialPolynomial_top _ _ hc]
      simp [coeff_initialPolynomial]

theorem degree_correct (p : BoundedPolynomialSyntax σ D) (x : σ → ℝ) :
    (degree p).eval x = ((real p x).natDegree : ℝ) := degreeScan_correct _ _ _

theorem leading_correct (p : BoundedPolynomialSyntax σ D) (x : σ → ℝ) :
    (leading p).eval x = (real p x).leadingCoeff := leadingScan_correct _ _ _

def zeroFormula (p : BoundedPolynomialSyntax σ D) : PolynomialBooleanSyntax σ :=
  (leading p).zeroFormula

theorem zeroFormula_correct (p : BoundedPolynomialSyntax σ D) (x : σ → ℝ) :
    (zeroFormula p).eval x = true ↔ real p x = 0 := by
  rw [zeroFormula, RationalExpressionSyntax.zeroFormula_correct, leading_correct,
    leadingCoeff_eq_zero]

def scale (p : BoundedPolynomialSyntax σ D) (a : RationalExpressionSyntax σ) :
    BoundedPolynomialSyntax σ D := fun i => .mul (p i) a

theorem scale_correct (p : BoundedPolynomialSyntax σ D) (a : RationalExpressionSyntax σ)
    (x : σ → ℝ) : real (scale p a) x = real p x * C (a.eval x) := by
  apply real_eq_of_coeff
  · exact natDegree_mul_le.trans (by simpa using real_degree p x)
  · intro i
    simp [scale, RationalExpressionSyntax.eval, coeff_mul_C, real_coeff_fin]

def chooseZero (key : RationalExpressionSyntax σ) (p q : BoundedPolynomialSyntax σ D) :
    BoundedPolynomialSyntax σ D := fun i => .chooseZero key (p i) (q i)

def choosePositive (key : RationalExpressionSyntax σ) (p q : BoundedPolynomialSyntax σ D) :
    BoundedPolynomialSyntax σ D := fun i => .choosePositive key (p i) (q i)

theorem chooseZero_correct (key : RationalExpressionSyntax σ)
    (p q : BoundedPolynomialSyntax σ D) (x : σ → ℝ) :
    real (chooseZero key p q) x = if key.eval x = 0 then real p x else real q x := by
  by_cases h : key.eval x = 0
  · rw [if_pos h]
    apply real_eq_of_coeff _ _ _ (real_degree p x)
    intro i; simp [chooseZero, RationalExpressionSyntax.eval, h, real_coeff_fin]
  · rw [if_neg h]
    apply real_eq_of_coeff _ _ _ (real_degree q x)
    intro i; simp [chooseZero, RationalExpressionSyntax.eval, h, real_coeff_fin]

theorem choosePositive_correct (key : RationalExpressionSyntax σ)
    (p q : BoundedPolynomialSyntax σ D) (x : σ → ℝ) :
    real (choosePositive key p q) x = if 0 < key.eval x then real p x else real q x := by
  by_cases h : 0 < key.eval x
  · rw [if_pos h]
    apply real_eq_of_coeff _ _ _ (real_degree p x)
    intro i; simp [choosePositive, RationalExpressionSyntax.eval, h, real_coeff_fin]
  · rw [if_neg h]
    apply real_eq_of_coeff _ _ _ (real_degree q x)
    intro i; simp [choosePositive, RationalExpressionSyntax.eval, h, real_coeff_fin]

end BoundedPolynomialSyntax
end Entropy
