/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Entropy.SignPatternElimination

namespace Entropy
namespace PolynomialProgram
variable {σ : Type}

def indeterminate : PolynomialProgram σ :=
  ⟨1, fun i => if i.val = 1 then .constant 1 else .constant 0⟩

theorem indeterminate_correct (x : σ → ℝ) : real (indeterminate (σ := σ)) x = Polynomial.X := by
  apply BoundedPolynomialSyntax.real_eq_of_coeff _ _ _ (by simp [indeterminate])
  intro i
  by_cases hi : i.val = 1
  · simp [indeterminate, hi, RationalExpressionSyntax.eval, Polynomial.coeff_X]
  · simp [indeterminate, hi, Ne.symm hi, RationalExpressionSyntax.eval, Polynomial.coeff_X]

end PolynomialProgram

namespace IntegerPolynomialSyntax
variable {σ : Type}

/-- View `none` as the univariate argument and `some i` as parameter `i`. -/
def specialize : IntegerPolynomialSyntax (Option σ) → PolynomialProgram σ
  | .constant a => .constant (.constant (a : ℚ))
  | .var none => .indeterminate
  | .var (some i) => .constant (.var i)
  | .add p q => .add (specialize p) (specialize q)
  | .mul p q => .mul (specialize p) (specialize q)
  | .neg p => .neg (specialize p)
  | .pow p n => .pow (specialize p) n

theorem specialize_correct (p : IntegerPolynomialSyntax (Option σ)) (x : σ → ℝ) (y : ℝ) :
    ((specialize p).real x).eval y = p.eval (fun i => Option.elim i y x) := by
  induction p with
  | constant a => simp [specialize, PolynomialProgram.constant_correct, RationalExpressionSyntax.eval, eval]
  | var i =>
    cases i <;> simp [specialize, PolynomialProgram.indeterminate_correct,
      PolynomialProgram.constant_correct, RationalExpressionSyntax.eval, eval]
  | add p q hp hq => simp [specialize, PolynomialProgram.add_correct, eval, hp, hq]
  | mul p q hp hq => simp [specialize, PolynomialProgram.mul_correct, eval, hp, hq]
  | neg p hp => simp [specialize, PolynomialProgram.neg_correct, eval, hp]
  | pow p n hp => simp [specialize, PolynomialProgram.pow_correct, eval, hp]

end IntegerPolynomialSyntax
end Entropy
