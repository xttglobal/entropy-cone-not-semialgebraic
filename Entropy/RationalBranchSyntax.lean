/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Entropy.PolynomialBooleanSyntax

namespace Entropy

structure PolynomialFractionSyntax (σ : Type) where
  numerator : IntegerPolynomialSyntax σ
  denominator : IntegerPolynomialSyntax σ

namespace PolynomialFractionSyntax
variable {σ : Type}

def literal (q : ℚ) : PolynomialFractionSyntax σ :=
  ⟨.constant q.num,.constant (q.den : ℤ)⟩

def polynomial (p : IntegerPolynomialSyntax σ) : PolynomialFractionSyntax σ :=
  ⟨p,.constant 1⟩

def add (p q : PolynomialFractionSyntax σ) : PolynomialFractionSyntax σ :=
  ⟨.add (.mul p.numerator q.denominator) (.mul p.denominator q.numerator),
    .mul p.denominator q.denominator⟩

def mul (p q : PolynomialFractionSyntax σ) : PolynomialFractionSyntax σ :=
  ⟨.mul p.numerator q.numerator,.mul p.denominator q.denominator⟩

def neg (p : PolynomialFractionSyntax σ) : PolynomialFractionSyntax σ :=
  ⟨.neg p.numerator,p.denominator⟩

def inv (p : PolynomialFractionSyntax σ) : PolynomialFractionSyntax σ :=
  ⟨p.denominator,p.numerator⟩

def value {R : Type} [Field R] (x : σ → R) (p : PolynomialFractionSyntax σ) : R :=
  p.numerator.eval x / p.denominator.eval x

end PolynomialFractionSyntax

abbrev RationalBranchSyntax (σ : Type) := PolynomialDecisionTree σ (PolynomialFractionSyntax σ)

namespace RationalBranchSyntax
variable {σ : Type}
open PolynomialDecisionTree

def literal (q : ℚ) : RationalBranchSyntax σ := .leaf (.literal q)

def polynomial (p : IntegerPolynomialSyntax σ) : RationalBranchSyntax σ := .leaf (.polynomial p)

def add (p q : RationalBranchSyntax σ) : RationalBranchSyntax σ :=
  p.bind (fun a => q.map (fun b => a.add b))

def mul (p q : RationalBranchSyntax σ) : RationalBranchSyntax σ :=
  p.bind (fun a => q.map (fun b => a.mul b))

def neg (p : RationalBranchSyntax σ) : RationalBranchSyntax σ := p.map PolynomialFractionSyntax.neg

/-- Inversion splits out zero explicitly, matching total field inversion.
Every reached fraction still has a nonzero denominator. -/
def inv (p : RationalBranchSyntax σ) : RationalBranchSyntax σ :=
  p.bind (fun a => .branch (.zero a.numerator) (.leaf (.literal 0)) (.leaf a.inv))

def zeroTest (p : RationalBranchSyntax σ) : PolynomialBooleanSyntax σ :=
  p.test (fun a => .zero a.numerator)

def positiveTest (p : RationalBranchSyntax σ) : PolynomialBooleanSyntax σ :=
  p.test (fun a => .positive (.mul a.numerator a.denominator))

noncomputable def real (p : RationalBranchSyntax σ) (x : σ → ℝ) : ℝ := (p.eval x).value x

def Valid (p : RationalBranchSyntax σ) : Prop :=
  ∀ x : σ → ℝ, (p.eval x).denominator.eval x ≠ 0

theorem literal_valid (q : ℚ) : Valid (literal (σ := σ) q) := by
  intro x
  simp only [literal,PolynomialDecisionTree.eval,PolynomialFractionSyntax.literal,
    IntegerPolynomialSyntax.eval,Int.cast_natCast]
  exact_mod_cast q.den_ne_zero

theorem literal_real (q : ℚ) (x : σ → ℝ) : real (literal q) x = (q : ℝ) := by
  simp only [real,literal,PolynomialDecisionTree.eval,PolynomialFractionSyntax.literal,
    PolynomialFractionSyntax.value,IntegerPolynomialSyntax.eval,Int.cast_natCast,Rat.cast_def]

theorem polynomial_valid (p : IntegerPolynomialSyntax σ) : Valid (polynomial p) := by
  intro x
  simp [polynomial,PolynomialDecisionTree.eval,PolynomialFractionSyntax.polynomial,
    IntegerPolynomialSyntax.eval]

theorem polynomial_real (p : IntegerPolynomialSyntax σ) (x : σ → ℝ) :
    real (polynomial p) x = p.eval x := by
  simp [real,polynomial,PolynomialDecisionTree.eval,PolynomialFractionSyntax.polynomial,
    PolynomialFractionSyntax.value,IntegerPolynomialSyntax.eval]

theorem add_valid {p q : RationalBranchSyntax σ} (hp : Valid p) (hq : Valid q) : Valid (add p q) := by
  intro x
  simpa only [add,eval_bind,eval_map,PolynomialFractionSyntax.add,IntegerPolynomialSyntax.eval]
    using mul_ne_zero (hp x) (hq x)

theorem add_real {p q : RationalBranchSyntax σ} (hp : Valid p) (hq : Valid q) (x : σ → ℝ) :
    real (add p q) x = real p x + real q x := by
  simp only [real,add,eval_bind,eval_map,PolynomialFractionSyntax.value,
    PolynomialFractionSyntax.add,IntegerPolynomialSyntax.eval]
  exact (div_add_div _ _ (hp x) (hq x)).symm

theorem mul_valid {p q : RationalBranchSyntax σ} (hp : Valid p) (hq : Valid q) : Valid (mul p q) := by
  intro x
  simpa only [mul,eval_bind,eval_map,PolynomialFractionSyntax.mul,IntegerPolynomialSyntax.eval]
    using mul_ne_zero (hp x) (hq x)

theorem mul_real (p q : RationalBranchSyntax σ) (x : σ → ℝ) :
    real (mul p q) x = real p x * real q x := by
  simp only [real,mul,eval_bind,eval_map,PolynomialFractionSyntax.value,
    PolynomialFractionSyntax.mul,IntegerPolynomialSyntax.eval]
  exact (div_mul_div_comm _ _ _ _).symm

theorem neg_valid {p : RationalBranchSyntax σ} (hp : Valid p) : Valid (neg p) := by
  intro x
  simpa only [neg,eval_map,PolynomialFractionSyntax.neg] using hp x

theorem neg_real (p : RationalBranchSyntax σ) (x : σ → ℝ) : real (neg p) x = -real p x := by
  simp [real,neg,eval_map,PolynomialFractionSyntax.neg,PolynomialFractionSyntax.value,
    IntegerPolynomialSyntax.eval,neg_div]

theorem inv_valid (p : RationalBranchSyntax σ) : Valid (inv p) := by
  intro x
  simp only [inv,eval_bind,PolynomialDecisionTree.eval,PolynomialBooleanSyntax.eval]
  by_cases hz : (p.eval x).numerator.eval x = 0
  · simp [hz,PolynomialFractionSyntax.literal,IntegerPolynomialSyntax.eval]
  · simp only [hz,decide_false,Bool.false_eq_true,if_false,PolynomialFractionSyntax.inv]
    exact hz

theorem inv_real (p : RationalBranchSyntax σ) (x : σ → ℝ) : real (inv p) x = (real p x)⁻¹ := by
  simp only [real,inv,eval_bind,PolynomialDecisionTree.eval,PolynomialBooleanSyntax.eval]
  by_cases hz : (p.eval x).numerator.eval x = 0
  · simp [hz,PolynomialFractionSyntax.literal,PolynomialFractionSyntax.value,IntegerPolynomialSyntax.eval]
  · simp [hz,PolynomialFractionSyntax.inv,PolynomialFractionSyntax.value,inv_div]

theorem zeroTest_correct {p : RationalBranchSyntax σ} (hp : Valid p) (x : σ → ℝ) :
    (zeroTest p).eval x = true ↔ real p x = 0 := by
  simp only [zeroTest,eval_test,PolynomialBooleanSyntax.eval,decide_eq_true_eq,
    real,PolynomialFractionSyntax.value,div_eq_zero_iff,hp x,or_false]

theorem positiveTest_correct (p : RationalBranchSyntax σ) (x : σ → ℝ) :
    (positiveTest p).eval x = true ↔ 0 < real p x := by
  simp only [positiveTest,eval_test,PolynomialBooleanSyntax.eval,decide_eq_true_eq,
    real,PolynomialFractionSyntax.value,IntegerPolynomialSyntax.eval,mul_pos_iff,div_pos_iff]

end RationalBranchSyntax
end Entropy
