/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Entropy.PolynomialBooleanElimination

namespace Entropy

/-- First-order real formulas with integer-polynomial atoms. `Option` extends
the variable scope at a binder, with `none` naming the newly bound variable. -/
inductive QuantifiedPolynomialSyntax : Type → Type 1 where
  | qf {σ : Type} : PolynomialBooleanSyntax σ → QuantifiedPolynomialSyntax σ
  | and {σ : Type} : QuantifiedPolynomialSyntax σ → QuantifiedPolynomialSyntax σ → QuantifiedPolynomialSyntax σ
  | or {σ : Type} : QuantifiedPolynomialSyntax σ → QuantifiedPolynomialSyntax σ → QuantifiedPolynomialSyntax σ
  | not {σ : Type} : QuantifiedPolynomialSyntax σ → QuantifiedPolynomialSyntax σ
  | ex {σ : Type} : QuantifiedPolynomialSyntax (Option σ) → QuantifiedPolynomialSyntax σ
  | all {σ : Type} : QuantifiedPolynomialSyntax (Option σ) → QuantifiedPolynomialSyntax σ

namespace QuantifiedPolynomialSyntax
variable {σ : Type}

def Holds : {σ : Type} → (σ → ℝ) → QuantifiedPolynomialSyntax σ → Prop
  | _, x, .qf p => p.eval x = true
  | _, x, .and p q => Holds x p ∧ Holds x q
  | _, x, .or p q => Holds x p ∨ Holds x q
  | _, x, .not p => ¬Holds x p
  | _, x, .ex p => ∃ y : ℝ, Holds (fun i => Option.elim i y x) p
  | _, x, .all p => ∀ y : ℝ, Holds (fun i => Option.elim i y x) p

/-- Structural recursion removes every real quantifier. The one-variable
eliminator and every coefficient operation are executable finite syntax. -/
def eliminate : {σ : Type} → QuantifiedPolynomialSyntax σ → PolynomialBooleanSyntax σ
  | _, .qf p => p
  | _, .and p q => .and (eliminate p) (eliminate q)
  | _, .or p q => .or (eliminate p) (eliminate q)
  | _, .not p => .not (eliminate p)
  | _, .ex p => PolynomialBooleanSyntax.eliminateExists (eliminate p)
  | _, .all p => PolynomialBooleanSyntax.eliminateForall (eliminate p)

theorem eliminate_correct (p : QuantifiedPolynomialSyntax σ) (x : σ → ℝ) :
    (eliminate p).eval x = true ↔ Holds x p := by
  induction p with
  | qf p => rfl
  | and p q hp hq =>
    simp only [eliminate, PolynomialBooleanSyntax.eval, Bool.and_eq_true, Holds, hp, hq]
  | or p q hp hq =>
    simp only [eliminate, PolynomialBooleanSyntax.eval, Bool.or_eq_true, Holds, hp, hq]
  | not p hp => simp only [eliminate, PolynomialBooleanSyntax.not_true_correct, Holds, hp]
  | ex p hp => simp only [eliminate, PolynomialBooleanSyntax.eliminateExists_correct, Holds, hp]
  | all p hp => simp only [eliminate, PolynomialBooleanSyntax.eliminateForall_correct, Holds, hp]

def decideClosed (p : QuantifiedPolynomialSyntax Empty) : Bool :=
  (eliminate p).decideClosed

/-- Correctness of an executable decision procedure for every closed formula,
including arbitrary finite alternation of existential and universal binders. -/
theorem decideClosed_correct (p : QuantifiedPolynomialSyntax Empty) :
    decideClosed p = true ↔ Holds Empty.elim p := by
  rw [decideClosed, PolynomialBooleanSyntax.decideClosed_correct, eliminate_correct]
  apply Iff.of_eq
  congr 1 <;> funext i <;> cases i

/-- This decision instance executes the certified Boolean algorithm. It is not
obtained from classical proposition decidability. -/
def decidableClosed (p : QuantifiedPolynomialSyntax Empty) : Decidable (Holds Empty.elim p) :=
  if h : decideClosed p = true then isTrue ((decideClosed_correct p).mp h)
  else isFalse (fun hp => h ((decideClosed_correct p).mpr hp))

end QuantifiedPolynomialSyntax
end Entropy
