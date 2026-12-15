/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Entropy.QuantifiedPolynomialDecision

namespace Entropy
namespace IntegerPolynomialSyntax
variable {σ τ : Type}

def rename (f : σ → τ) : IntegerPolynomialSyntax σ → IntegerPolynomialSyntax τ
  | .constant a => .constant a
  | .var i => .var (f i)
  | .add p q => .add (rename f p) (rename f q)
  | .mul p q => .mul (rename f p) (rename f q)
  | .neg p => .neg (rename f p)
  | .pow p n => .pow (rename f p) n

theorem eval_rename (p : IntegerPolynomialSyntax σ) (f : σ → τ) (x : τ → ℝ) :
    (rename f p).eval x = p.eval (fun i => x (f i)) := by
  induction p <;> simp_all [rename, eval]

end IntegerPolynomialSyntax

namespace PolynomialBooleanSyntax
variable {σ τ : Type}

def rename (f : σ → τ) : PolynomialBooleanSyntax σ → PolynomialBooleanSyntax τ
  | .truth b => .truth b
  | .zero p => .zero (p.rename f)
  | .positive p => .positive (p.rename f)
  | .and p q => .and (rename f p) (rename f q)
  | .or p q => .or (rename f p) (rename f q)
  | .not p => .not (rename f p)

theorem eval_rename (p : PolynomialBooleanSyntax σ) (f : σ → τ) (x : τ → ℝ) :
    (rename f p).eval x = p.eval (fun i => x (f i)) := by
  induction p <;> simp_all [rename, eval, IntegerPolynomialSyntax.eval_rename]

end PolynomialBooleanSyntax

namespace QuantifiedPolynomialSyntax
variable {σ τ : Type}

def rename : {σ τ : Type} → (σ → τ) → QuantifiedPolynomialSyntax σ → QuantifiedPolynomialSyntax τ
  | _, _, f, .qf p => .qf (p.rename f)
  | _, _, f, .and p q => .and (rename f p) (rename f q)
  | _, _, f, .or p q => .or (rename f p) (rename f q)
  | _, _, f, .not p => .not (rename f p)
  | _, _, f, .ex p => .ex (rename (Option.map f) p)
  | _, _, f, .all p => .all (rename (Option.map f) p)

theorem extendedAssignment_rename (f : σ → τ) (x : τ → ℝ) (y : ℝ) :
    (fun i => Option.elim (Option.map f i) y x) =
      (fun i => Option.elim i y (fun j => x (f j))) := by
  funext i
  cases i <;> rfl

theorem holds_rename (p : QuantifiedPolynomialSyntax σ) (f : σ → τ) (x : τ → ℝ) :
    Holds x (rename f p) ↔ Holds (fun i => x (f i)) p := by
  induction p generalizing τ with
  | qf p => simp only [rename, Holds, PolynomialBooleanSyntax.eval_rename]
  | and p q hp hq => simp only [rename, Holds, hp, hq]
  | or p q hp hq => simp only [rename, Holds, hp, hq]
  | not p hp => simp only [rename, Holds, hp]
  | ex p hp => simp only [rename, Holds, hp, extendedAssignment_rename]
  | all p hp => simp only [rename, Holds, hp, extendedAssignment_rename]

end QuantifiedPolynomialSyntax
end Entropy
