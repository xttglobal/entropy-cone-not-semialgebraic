/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Entropy.BoundedRemainderSyntax
import Mathlib.Algebra.Polynomial.Derivative

namespace Entropy
namespace RationalExpressionSyntax
variable {σ : Type}

def sumRange (f : ℕ → RationalExpressionSyntax σ) : ℕ → RationalExpressionSyntax σ
  | 0 => .constant 0
  | n + 1 => .add (sumRange f n) (f n)

theorem sumRange_correct (f : ℕ → RationalExpressionSyntax σ) (n : ℕ) (x : σ → ℝ) :
    (sumRange f n).eval x = ∑ i ∈ Finset.range n, (f i).eval x := by
  induction n with
  | zero => simp [sumRange, eval]
  | succ n ih => simp [sumRange, eval, ih, Finset.sum_range_succ]

end RationalExpressionSyntax

namespace BoundedPolynomialSyntax
open Polynomial
variable {σ : Type} {D E : ℕ}

def resize (E : ℕ) (p : BoundedPolynomialSyntax σ D) : BoundedPolynomialSyntax σ E :=
  fun i => coefficient p i.val

theorem resize_correct_of_degree (p : BoundedPolynomialSyntax σ D) (x : σ → ℝ)
    (h : (real p x).natDegree ≤ E) : real (resize E p) x = real p x := by
  apply real_eq_of_coeff _ _ _ h
  intro i
  exact (real_coeff p x i.val).symm

theorem resize_correct (p : BoundedPolynomialSyntax σ D) (h : D ≤ E) (x : σ → ℝ) :
    real (resize E p) x = real p x :=
  resize_correct_of_degree p x ((real_degree p x).trans h)

def constant (a : RationalExpressionSyntax σ) : BoundedPolynomialSyntax σ D :=
  fun i => if i.val = 0 then a else .constant 0

theorem constant_correct (a : RationalExpressionSyntax σ) (x : σ → ℝ) :
    real (constant (D := D) a) x = C (a.eval x) := by
  apply real_eq_of_coeff _ _ _ (by simp)
  intro i
  by_cases hi : i.val = 0 <;> simp [constant, hi, RationalExpressionSyntax.eval, coeff_C]

def neg (p : BoundedPolynomialSyntax σ D) : BoundedPolynomialSyntax σ D :=
  fun i => .neg (p i)

theorem neg_correct (p : BoundedPolynomialSyntax σ D) (x : σ → ℝ) :
    real (neg p) x = -real p x := by
  apply real_eq_of_coeff _ _ _ (by simpa using real_degree p x)
  intro i
  simp [neg, RationalExpressionSyntax.eval, real_coeff_fin]

def add (p q : BoundedPolynomialSyntax σ D) : BoundedPolynomialSyntax σ D :=
  fun i => .add (p i) (q i)

theorem add_correct (p q : BoundedPolynomialSyntax σ D) (x : σ → ℝ) :
    real (add p q) x = real p x + real q x := by
  apply real_eq_of_coeff _ _ _ ((natDegree_add_le _ _).trans (max_le (real_degree p x) (real_degree q x)))
  intro i
  simp [add, RationalExpressionSyntax.eval, real_coeff_fin]

def mul (p : BoundedPolynomialSyntax σ D) (q : BoundedPolynomialSyntax σ E) :
    BoundedPolynomialSyntax σ (D + E) := fun i =>
  .sumRange (fun j => .mul (coefficient p j) (coefficient q (i.val - j))) (i.val + 1)

theorem mul_correct (p : BoundedPolynomialSyntax σ D) (q : BoundedPolynomialSyntax σ E)
    (x : σ → ℝ) : real (mul p q) x = real p x * real q x := by
  apply real_eq_of_coeff _ _ _ (natDegree_mul_le_of_le (real_degree p x) (real_degree q x))
  intro i
  simp only [mul, RationalExpressionSyntax.sumRange_correct, RationalExpressionSyntax.eval,
    coeff_mul, real_coeff]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (coefficient p a).eval x * (coefficient q b).eval x) i.val).symm

def derivative (p : BoundedPolynomialSyntax σ D) : BoundedPolynomialSyntax σ D :=
  fun i => .mul (coefficient p (i.val + 1)) (.constant (i.val + 1))

theorem derivative_correct (p : BoundedPolynomialSyntax σ D) (x : σ → ℝ) :
    real (derivative p) x = (real p x).derivative := by
  apply real_eq_of_coeff _ _ _ ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (real_degree p x)))
  intro i
  simp [derivative, RationalExpressionSyntax.eval, coeff_derivative, real_coeff]

def pow (p : BoundedPolynomialSyntax σ D) : (n : ℕ) → BoundedPolynomialSyntax σ (D * n)
  | 0 => constant (.constant 1)
  | n + 1 => resize (D * (n + 1)) (mul p (pow p n))

theorem pow_correct (p : BoundedPolynomialSyntax σ D) (n : ℕ) (x : σ → ℝ) :
    real (pow p n) x = real p x ^ n := by
  induction n with
  | zero => simp [pow, constant_correct, RationalExpressionSyntax.eval]
  | succ n ih =>
    rw [pow, resize_correct _ (by simp [Nat.mul_add, Nat.add_comm]), mul_correct, ih, pow_succ']

end BoundedPolynomialSyntax
end Entropy
