/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Entropy.IntegerPolynomialSyntax
import Mathlib.Data.Rat.Cast.Order

namespace Entropy
namespace IntegerPolynomialSyntax
variable {σ : Type}

/-- Direct evaluation uses ordinary ring operations, without the noncomputable
multivariate-polynomial representation. In particular it executes over Q. -/
def eval {R : Type} [Ring R] (x : σ → R) : IntegerPolynomialSyntax σ → R
  | .constant a => a
  | .var i => x i
  | .add p q => eval x p + eval x q
  | .mul p q => eval x p * eval x q
  | .neg p => -eval x p
  | .pow p k => eval x p ^ k

theorem eval_map {R S : Type} [Ring R] [Ring S] (f : R →+* S)
    (x : σ → R) (p : IntegerPolynomialSyntax σ) :
    eval (fun i => f (x i)) p = f (eval x p) := by
  induction p with
  | constant a => simp [eval]
  | var i => rfl
  | add p q hp hq => simp [eval,hp,hq]
  | mul p q hp hq => simp [eval,hp,hq]
  | neg p hp => simp [eval,hp]
  | pow p k hp => simp [eval,hp]

theorem eval_polynomial {R : Type} [CommRing R] (x : σ → R)
    (p : IntegerPolynomialSyntax σ) :
    eval x p = MvPolynomial.eval₂Hom (Int.castRingHom R) x p.polynomial := by
  induction p <;> simp_all [eval,polynomial]

theorem eval_rat_cast (x : σ → ℚ) (p : IntegerPolynomialSyntax σ) :
    eval (fun i => (x i : ℝ)) p = (eval (R := ℚ) x p : ℝ) :=
  eval_map (Rat.castHom ℝ) x p

end IntegerPolynomialSyntax

/-- Quantifier-free sign formulas with executable Boolean connectives. -/
inductive PolynomialBooleanSyntax (σ : Type) where
  | truth : Bool → PolynomialBooleanSyntax σ
  | zero : IntegerPolynomialSyntax σ → PolynomialBooleanSyntax σ
  | positive : IntegerPolynomialSyntax σ → PolynomialBooleanSyntax σ
  | and : PolynomialBooleanSyntax σ → PolynomialBooleanSyntax σ → PolynomialBooleanSyntax σ
  | or : PolynomialBooleanSyntax σ → PolynomialBooleanSyntax σ → PolynomialBooleanSyntax σ
  | not : PolynomialBooleanSyntax σ → PolynomialBooleanSyntax σ

namespace PolynomialBooleanSyntax
variable {σ : Type}

def eval {R : Type} [Ring R] [LinearOrder R] (x : σ → R) : PolynomialBooleanSyntax σ → Bool
  | .truth b => b
  | .zero p => decide (p.eval x = 0)
  | .positive p => decide (0 < p.eval x)
  | .and p q => eval x p && eval x q
  | .or p q => eval x p || eval x q
  | .not p => !(eval x p)

theorem eval_rat_cast (x : σ → ℚ) (p : PolynomialBooleanSyntax σ) :
    eval (fun i => (x i : ℝ)) p = eval x p := by
  induction p <;> simp_all [eval,IntegerPolynomialSyntax.eval_rat_cast]

/-- Evaluation of a closed integer-polynomial Boolean formula is executable. -/
def decideClosed (p : PolynomialBooleanSyntax Empty) : Bool :=
  eval (fun i => nomatch i : Empty → ℚ) p

theorem decideClosed_correct (p : PolynomialBooleanSyntax Empty) :
    decideClosed p = eval (fun i => nomatch i : Empty → ℝ) p := by
  change eval (fun i => nomatch i : Empty → ℚ) p = _
  calc
    _ = eval (fun i : Empty => ((nomatch i : ℚ) : ℝ)) p :=
      (eval_rat_cast (fun i => nomatch i : Empty → ℚ) p).symm
    _ = _ := by congr 1; funext i; cases i

end PolynomialBooleanSyntax

/-- Finite branching syntax for coefficient algorithms. Branch conditions
are themselves finite polynomial formulas, not oracles for real numbers. -/
inductive PolynomialDecisionTree (σ α : Type) where
  | leaf : α → PolynomialDecisionTree σ α
  | branch : PolynomialBooleanSyntax σ → PolynomialDecisionTree σ α →
      PolynomialDecisionTree σ α → PolynomialDecisionTree σ α

namespace PolynomialDecisionTree
variable {σ α β : Type}

def bind (t : PolynomialDecisionTree σ α) (f : α → PolynomialDecisionTree σ β) :
    PolynomialDecisionTree σ β :=
  match t with
  | .leaf a => f a
  | .branch c t e => .branch c (bind t f) (bind e f)

def map (f : α → β) (t : PolynomialDecisionTree σ α) : PolynomialDecisionTree σ β :=
  t.bind (fun a => .leaf (f a))

def eval {R : Type} [Ring R] [LinearOrder R] (x : σ → R) : PolynomialDecisionTree σ α → α
  | .leaf a => a
  | .branch c t e => if c.eval x then eval x t else eval x e

theorem eval_bind {R : Type} [Ring R] [LinearOrder R] (x : σ → R)
    (t : PolynomialDecisionTree σ α) (f : α → PolynomialDecisionTree σ β) :
    (t.bind f).eval x = (f (t.eval x)).eval x := by
  induction t with
  | leaf a => rfl
  | branch c t e ht he =>
    cases hc : c.eval x <;> simp [bind,eval,hc,ht,he]

theorem eval_map {R : Type} [Ring R] [LinearOrder R] (x : σ → R)
    (f : α → β) (t : PolynomialDecisionTree σ α) : (t.map f).eval x = f (t.eval x) := by
  rw [map,eval_bind]
  rfl

/-- Convert any test on the reached leaf to one finite Boolean sign formula. -/
def test (f : α → PolynomialBooleanSyntax σ) : PolynomialDecisionTree σ α → PolynomialBooleanSyntax σ
  | .leaf a => f a
  | .branch c t e => .or (.and c (test f t)) (.and (.not c) (test f e))

theorem eval_test {R : Type} [Ring R] [LinearOrder R] (x : σ → R)
    (f : α → PolynomialBooleanSyntax σ) (t : PolynomialDecisionTree σ α) :
    (t.test f).eval x = (f (t.eval x)).eval x := by
  induction t with
  | leaf a => rfl
  | branch c t e ht he =>
    simp only [test,PolynomialBooleanSyntax.eval,eval,ht,he]
    cases c.eval x <;> simp

end PolynomialDecisionTree
end Entropy
