/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Entropy.PolynomialProgram
import Mathlib.Algebra.BigOperators.Fin

namespace Entropy
namespace RationalExpressionSyntax
variable {σ : Type}

def sumList (ps : List (RationalExpressionSyntax σ)) : RationalExpressionSyntax σ :=
  ps.foldr .add (.constant 0)

theorem sumList_correct (ps : List (RationalExpressionSyntax σ)) (x : σ → ℝ) :
    (sumList ps).eval x = (ps.map (fun p => p.eval x)).sum := by
  induction ps with
  | nil => simp [sumList, eval]
  | cons p ps ih => simpa [sumList, eval] using congrArg (fun y => p.eval x + y) ih

def sumFin {n : ℕ} (p : Fin n → RationalExpressionSyntax σ) : RationalExpressionSyntax σ :=
  sumList (List.ofFn p)

theorem sumFin_correct {n : ℕ} (p : Fin n → RationalExpressionSyntax σ) (x : σ → ℝ) :
    (sumFin p).eval x = ∑ i, (p i).eval x := by
  simp [sumFin, sumList_correct, List.map_ofFn, List.sum_ofFn]

end RationalExpressionSyntax

namespace PolynomialProgram
open SPLP.RealElimination
variable {σ : Type} {n : ℕ}

/-- Explicit base-three enumeration; no chosen ordering of a finite set. -/
def exponentVector (j : Fin (3 ^ n)) : Fin n → Fin 3 := finFunctionFinEquiv.symm j

theorem sum_exponentVector (f : (Fin n → Fin 3) → ℝ) :
    (∑ j : Fin (3 ^ n), f (exponentVector j)) = ∑ e : Fin n → Fin 3, f e :=
  finFunctionFinEquiv.symm.sum_comp f

/-- The finite selector identity evaluated through executable Sturm root queries. -/
def rootPatternCount (H : PolynomialProgram σ) (p : Fin n → PolynomialProgram σ)
    (s : Fin n → SignType) : RationalExpressionSyntax σ :=
  .sumFin (fun j : Fin (3 ^ n) =>
    .mul (.constant (∏ i, selectorCoeff (s i) (exponentVector j i)))
      (rootQuery H (exponentProduct p (exponentVector j))))

theorem rootPatternCount_correct (H : PolynomialProgram σ) (p : Fin n → PolynomialProgram σ)
    (s : Fin n → SignType) (x : σ → ℝ) :
    (rootPatternCount H p s).eval x = (patternCount (real H x) (fun i => real (p i) x) s : ℝ) := by
  simp only [rootPatternCount, RationalExpressionSyntax.sumFin_correct,
    RationalExpressionSyntax.eval, rootQuery_correct, exponentProduct_correct]
  rw [sum_exponentVector (fun e => ((∏ i, selectorCoeff (s i) (e i) : ℚ) : ℝ) *
    (tarskiQuery (real H x) (exponentPolynomial (fun i => real (p i) x) e) : ℝ))]
  have h := congrArg (fun a : ℚ => (a : ℝ))
    (patternCount_eq_queries (real H x) (fun i => real (p i) x) s).symm
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr
  · ext e; simp
  · intro e _; rfl

def rootPattern (H : PolynomialProgram σ) (p : Fin n → PolynomialProgram σ)
    (s : Fin n → SignType) : PolynomialBooleanSyntax σ :=
  (rootPatternCount H p s).positiveFormula

theorem rootPattern_correct (H : PolynomialProgram σ) (p : Fin n → PolynomialProgram σ)
    (s : Fin n → SignType) (x : σ → ℝ) (hH : real H x ≠ 0) :
    (rootPattern H p s).eval x = true ↔
      ∃ y : ℝ, (real H x).eval y = 0 ∧ ∀ i, SignType.sign ((real (p i) x).eval y) = s i := by
  rw [rootPattern, RationalExpressionSyntax.positiveFormula_correct, rootPatternCount_correct,
    Nat.cast_pos]
  exact (exists_root_pattern_iff_count_pos hH (fun i => real (p i) x) s).symm

end PolynomialProgram
end Entropy
