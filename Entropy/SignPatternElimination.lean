/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Entropy.RootPatternSyntax

namespace Entropy
namespace PolynomialBooleanSyntax
variable {σ : Type}

def allList : List (PolynomialBooleanSyntax σ) → PolynomialBooleanSyntax σ
  | [] => .truth true
  | p :: ps => .and p (allList ps)

def anyList : List (PolynomialBooleanSyntax σ) → PolynomialBooleanSyntax σ
  | [] => .truth false
  | p :: ps => .or p (anyList ps)

theorem allList_correct (ps : List (PolynomialBooleanSyntax σ)) (x : σ → ℝ) :
    (allList ps).eval x = true ↔ ∀ p ∈ ps, p.eval x = true := by
  induction ps with
  | nil => simp [allList, eval]
  | cons p ps ih => simp [allList, eval, ih]

theorem anyList_correct (ps : List (PolynomialBooleanSyntax σ)) (x : σ → ℝ) :
    (anyList ps).eval x = true ↔ ∃ p ∈ ps, p.eval x = true := by
  induction ps with
  | nil => simp [anyList, eval]
  | cons p ps ih => simp [anyList, eval, ih]

def allFin {n : ℕ} (p : Fin n → PolynomialBooleanSyntax σ) : PolynomialBooleanSyntax σ :=
  allList (List.ofFn p)

def anyFin {n : ℕ} (p : Fin n → PolynomialBooleanSyntax σ) : PolynomialBooleanSyntax σ :=
  anyList (List.ofFn p)

theorem allFin_correct {n : ℕ} (p : Fin n → PolynomialBooleanSyntax σ) (x : σ → ℝ) :
    (allFin p).eval x = true ↔ ∀ i, (p i).eval x = true := by
  simp [allFin, allList_correct]

theorem anyFin_correct {n : ℕ} (p : Fin n → PolynomialBooleanSyntax σ) (x : σ → ℝ) :
    (anyFin p).eval x = true ↔ ∃ i, (p i).eval x = true := by
  simp [anyFin, anyList_correct]

end PolynomialBooleanSyntax

namespace RationalExpressionSyntax
variable {σ : Type}

def signFormula (p : RationalExpressionSyntax σ) : SignType → PolynomialBooleanSyntax σ
  | .zero => p.zeroFormula
  | .neg => (RationalExpressionSyntax.neg p).positiveFormula
  | .pos => p.positiveFormula

theorem signFormula_correct (p : RationalExpressionSyntax σ) (s : SignType) (x : σ → ℝ) :
    (signFormula p s).eval x = true ↔ SignType.sign (p.eval x) = s := by
  cases s with
  | zero => simp only [signFormula, zeroFormula_correct, SignType.zero_eq_zero, sign_eq_zero_iff]
  | neg => simp only [signFormula, positiveFormula_correct, eval,
      SignType.neg_eq_neg_one, sign_eq_neg_one_iff, neg_pos]
  | pos => simp only [signFormula, positiveFormula_correct, SignType.pos_eq_one, sign_eq_one_iff]

end RationalExpressionSyntax

namespace PolynomialProgram
open SPLP.RealElimination
variable {σ : Type} {n : ℕ}

def realizablePattern (p : Fin n → PolynomialProgram σ) (s : Fin n → SignType) :
    PolynomialBooleanSyntax σ :=
  .or (.allFin (fun i => (BoundedPolynomialSyntax.positiveInfinity (p i).coefficients).signFormula (s i)))
    (.or (.allFin (fun i => (BoundedPolynomialSyntax.negativeInfinity (p i).coefficients).signFormula (s i)))
      (rootPattern (critical (familyProduct p)) p s))

/-- A finite integer-polynomial formula for realization of a prescribed sign
vector by one real argument. Zero polynomials and empty families are included. -/
theorem realizablePattern_correct (p : Fin n → PolynomialProgram σ) (s : Fin n → SignType)
    (x : σ → ℝ) : (realizablePattern p s).eval x = true ↔
      ∃ y : ℝ, ∀ i, SignType.sign ((real (p i) x).eval y) = s i := by
  have hH : real (critical (familyProduct p)) x ≠ 0 := by
    rw [critical_correct, familyProduct_correct]
    exact criticalPolynomial_ne_zero (familyProduct_ne_zero _)
  simp only [realizablePattern, PolynomialBooleanSyntax.eval, Bool.or_eq_true,
    PolynomialBooleanSyntax.allFin_correct, RationalExpressionSyntax.signFormula_correct,
    BoundedPolynomialSyntax.positiveInfinity_correct, BoundedPolynomialSyntax.negativeInfinity_correct,
    sign_positiveInfinity, sign_negativeInfinity, rootPattern_correct _ _ _ x hH,
    critical_correct, familyProduct_correct]
  exact (exists_sign_condition_iff_tails_roots (fun i => real (p i) x)
    (fun z => ∀ i, z i = s i)).symm

def signIndex : SignType → Fin 3
  | .zero => 0
  | .neg => 1
  | .pos => 2

def indexSign (i : Fin 3) : SignType :=
  if i = 0 then .zero else if i = 1 then .neg else .pos

theorem indexSign_signIndex (s : SignType) : indexSign (signIndex s) = s := by
  cases s <;> rfl

def signVector (j : Fin (3 ^ n)) : Fin n → SignType :=
  fun i => indexSign (exponentVector j i)

theorem signVector_surjective : Function.Surjective (signVector (n := n)) := by
  intro s
  refine ⟨finFunctionFinEquiv (fun i => signIndex (s i)), ?_⟩
  funext i
  simp only [signVector, exponentVector, Equiv.symm_apply_apply, indexSign_signIndex]

/-- Eliminate a real argument from any executable predicate on a finite sign
vector, returning literal integer-polynomial Boolean syntax in the parameters. -/
def eliminateSigns (p : Fin n → PolynomialProgram σ) (accept : (Fin n → SignType) → Bool) :
    PolynomialBooleanSyntax σ :=
  .anyFin (fun j : Fin (3 ^ n) =>
    .and (.truth (accept (signVector j))) (realizablePattern p (signVector j)))

theorem eliminateSigns_correct (p : Fin n → PolynomialProgram σ)
    (accept : (Fin n → SignType) → Bool) (x : σ → ℝ) :
    (eliminateSigns p accept).eval x = true ↔
      ∃ y : ℝ, accept (fun i => SignType.sign ((real (p i) x).eval y)) = true := by
  simp only [eliminateSigns, PolynomialBooleanSyntax.anyFin_correct,
    PolynomialBooleanSyntax.eval, Bool.and_eq_true, realizablePattern_correct]
  constructor
  · rintro ⟨j, ha, y, hy⟩
    exact ⟨y, (congrArg accept (funext hy)).trans ha⟩
  · rintro ⟨y, hy⟩
    obtain ⟨j, hj⟩ := signVector_surjective (fun i => SignType.sign ((real (p i) x).eval y))
    exact ⟨j, by simpa only [hj] using hy, y, fun i => (congrFun hj i).symm⟩

end PolynomialProgram
end Entropy
