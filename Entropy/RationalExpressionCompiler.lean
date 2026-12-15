/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Entropy.RationalBranchSyntax

namespace Entropy
namespace RationalBranchSyntax
variable {σ : Type}

theorem branch_valid (c : PolynomialBooleanSyntax σ) {p q : RationalBranchSyntax σ}
    (hp : Valid p) (hq : Valid q) : Valid (.branch c p q) := by
  intro x
  cases hc : c.eval x with
  | false => simpa only [PolynomialDecisionTree.eval,hc,Bool.false_eq_true,if_false] using hq x
  | true => simpa only [PolynomialDecisionTree.eval,hc,if_true] using hp x

theorem branch_real (c : PolynomialBooleanSyntax σ) (p q : RationalBranchSyntax σ) (x : σ → ℝ) :
    real (.branch c p q) x = if c.eval x then real p x else real q x := by
  unfold real
  simp only [PolynomialDecisionTree.eval]
  split <;> rfl

end RationalBranchSyntax

/-- Coefficient programs with explicit finite branches. Loops used by the
eliminator will be unfolded to a proved finite fuel bound before compilation. -/
inductive RationalExpressionSyntax (σ : Type) where
  | constant : ℚ → RationalExpressionSyntax σ
  | var : σ → RationalExpressionSyntax σ
  | add : RationalExpressionSyntax σ → RationalExpressionSyntax σ → RationalExpressionSyntax σ
  | mul : RationalExpressionSyntax σ → RationalExpressionSyntax σ → RationalExpressionSyntax σ
  | neg : RationalExpressionSyntax σ → RationalExpressionSyntax σ
  | inv : RationalExpressionSyntax σ → RationalExpressionSyntax σ
  | chooseZero : RationalExpressionSyntax σ → RationalExpressionSyntax σ →
      RationalExpressionSyntax σ → RationalExpressionSyntax σ
  | choosePositive : RationalExpressionSyntax σ → RationalExpressionSyntax σ →
      RationalExpressionSyntax σ → RationalExpressionSyntax σ

namespace RationalExpressionSyntax
variable {σ : Type}

def eval {R : Type} [Field R] [LinearOrder R] (x : σ → R) : RationalExpressionSyntax σ → R
  | .constant q => q
  | .var i => x i
  | .add p q => eval x p + eval x q
  | .mul p q => eval x p * eval x q
  | .neg p => -eval x p
  | .inv p => (eval x p)⁻¹
  | .chooseZero p t e => if eval x p = 0 then eval x t else eval x e
  | .choosePositive p t e => if 0 < eval x p then eval x t else eval x e

def compile : RationalExpressionSyntax σ → RationalBranchSyntax σ
  | .constant q => RationalBranchSyntax.literal q
  | .var i => RationalBranchSyntax.polynomial (.var i)
  | .add p q => RationalBranchSyntax.add (compile p) (compile q)
  | .mul p q => RationalBranchSyntax.mul (compile p) (compile q)
  | .neg p => RationalBranchSyntax.neg (compile p)
  | .inv p => RationalBranchSyntax.inv (compile p)
  | .chooseZero p t e => .branch ((compile p).zeroTest) (compile t) (compile e)
  | .choosePositive p t e => .branch ((compile p).positiveTest) (compile t) (compile e)

/-- The compiler maintains nonzero denominators on every reached branch,
including when a program evaluates an inverse at zero. -/
theorem compile_valid (p : RationalExpressionSyntax σ) : RationalBranchSyntax.Valid (compile p) := by
  induction p with
  | constant q => exact RationalBranchSyntax.literal_valid q
  | var i => exact RationalBranchSyntax.polynomial_valid _
  | add p q hp hq => exact RationalBranchSyntax.add_valid hp hq
  | mul p q hp hq => exact RationalBranchSyntax.mul_valid hp hq
  | neg p hp => exact RationalBranchSyntax.neg_valid hp
  | inv p _ => exact RationalBranchSyntax.inv_valid _
  | chooseZero p t e _ ht he => exact RationalBranchSyntax.branch_valid _ ht he
  | choosePositive p t e _ ht he => exact RationalBranchSyntax.branch_valid _ ht he

theorem compile_correct (p : RationalExpressionSyntax σ) (x : σ → ℝ) :
    RationalBranchSyntax.real (compile p) x = eval x p := by
  induction p with
  | constant q => exact RationalBranchSyntax.literal_real q x
  | var i => exact RationalBranchSyntax.polynomial_real _ x
  | add p q hp hq =>
    simp only [compile,RationalBranchSyntax.add_real (compile_valid p) (compile_valid q),eval,hp,hq]
  | mul p q hp hq => simp only [compile,RationalBranchSyntax.mul_real,eval,hp,hq]
  | neg p hp => simp only [compile,RationalBranchSyntax.neg_real,eval,hp]
  | inv p hp => simp only [compile,RationalBranchSyntax.inv_real,eval,hp]
  | chooseZero p t e hp ht he =>
    simp only [compile,RationalBranchSyntax.branch_real,
      RationalBranchSyntax.zeroTest_correct (compile_valid p),eval,hp,ht,he]
  | choosePositive p t e hp ht he =>
    simp only [compile,RationalBranchSyntax.branch_real,
      RationalBranchSyntax.positiveTest_correct,eval,hp,ht,he]

def zeroFormula (p : RationalExpressionSyntax σ) : PolynomialBooleanSyntax σ :=
  (compile p).zeroTest

def positiveFormula (p : RationalExpressionSyntax σ) : PolynomialBooleanSyntax σ :=
  (compile p).positiveTest

theorem zeroFormula_correct (p : RationalExpressionSyntax σ) (x : σ → ℝ) :
    (zeroFormula p).eval x = true ↔ eval x p = 0 := by
  rw [zeroFormula,RationalBranchSyntax.zeroTest_correct (compile_valid p),compile_correct]

theorem positiveFormula_correct (p : RationalExpressionSyntax σ) (x : σ → ℝ) :
    (positiveFormula p).eval x = true ↔ 0 < eval x p := by
  rw [positiveFormula,RationalBranchSyntax.positiveTest_correct,compile_correct]

end RationalExpressionSyntax
end Entropy
