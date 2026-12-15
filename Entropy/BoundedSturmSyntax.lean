/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Entropy.BoundedPolynomialArithmetic
import SPLP.PolynomialSturmFuel
import SPLP.RationalSturmEndpoints

namespace Entropy
open SPLP.RealElimination

namespace RationalExpressionSyntax
variable {σ : Type}

def sturmSign (a : RationalExpressionSyntax σ) : RationalExpressionSyntax σ :=
  .choosePositive a (.constant 1) (.chooseZero a (.constant 0) (.constant (-1)))

theorem sturmSign_correct (a : RationalExpressionSyntax σ) (x : σ → ℝ) :
    (sturmSign a).eval x = (Sturm.sgn (a.eval x) : ℝ) := by
  by_cases hp : 0 < a.eval x <;> by_cases hz : a.eval x = 0 <;>
    simp [sturmSign, eval, Sturm.sgn, hp, hz]

end RationalExpressionSyntax

namespace BoundedPolynomialSyntax
variable {σ : Type} {D : ℕ}

def positiveInfinity (p : BoundedPolynomialSyntax σ D) : RationalExpressionSyntax σ :=
  (leading p).sturmSign

def negativeInfinity (p : BoundedPolynomialSyntax σ D) : RationalExpressionSyntax σ :=
  .mul (.selectNat (degree p) (fun n => .constant (if Even n then 1 else -1)) D)
    (positiveInfinity p)

theorem positiveInfinity_correct (p : BoundedPolynomialSyntax σ D) (x : σ → ℝ) :
    (positiveInfinity p).eval x = (Sturm.sgn_pos_inf (real p x) : ℝ) := by
  simp only [positiveInfinity, RationalExpressionSyntax.sturmSign_correct, leading_correct,
    Sturm.sgn_pos_inf]

theorem negativeInfinity_correct (p : BoundedPolynomialSyntax σ D) (x : σ → ℝ) :
    (negativeInfinity p).eval x = (Sturm.sgn_neg_inf (real p x) : ℝ) := by
  simp only [negativeInfinity, RationalExpressionSyntax.eval]
  rw [RationalExpressionSyntax.eval_selectNat _ _ _ D (real p x).natDegree
    (real_degree p x) (degree_correct p x), positiveInfinity_correct]
  by_cases h : Even (real p x).natDegree <;>
    simp [RationalExpressionSyntax.eval, Sturm.sgn_neg_inf, Sturm.sgn_pos_inf, h]

def endpoint (negative : Bool) (p : BoundedPolynomialSyntax σ D) : RationalExpressionSyntax σ :=
  if negative then negativeInfinity p else positiveInfinity p

noncomputable def endpointSign (negative : Bool) (p : Polynomial ℝ) : ℝ :=
  if negative then Sturm.sgn_neg_inf p else Sturm.sgn_pos_inf p

theorem endpoint_correct (negative : Bool) (p : BoundedPolynomialSyntax σ D) (x : σ → ℝ) :
    (endpoint negative p).eval x = endpointSign negative (real p x) := by
  cases negative <;> simp [endpoint, endpointSign, positiveInfinity_correct, negativeInfinity_correct]

theorem endpointSign_ne_zero (negative : Bool) (p : Polynomial ℝ) (hp : p ≠ 0) :
    endpointSign negative p ≠ 0 := by
  have hsg : Sturm.sgn p.leadingCoeff ≠ 0 := by
    intro h
    exact hp (Polynomial.leadingCoeff_eq_zero.mp ((Sturm.sgn_sgn_zero _).mp h))
  cases negative with
  | false => simpa [endpointSign, Sturm.sgn_pos_inf] using hsg
  | true =>
    by_cases he : Even p.natDegree <;>
      simpa [endpointSign, Sturm.sgn_neg_inf, he] using hsg

/-- Count sign changes while computing the finite Sturm recurrence. Keeping the
last endpoint sign avoids a decision tree of variable-length polynomial lists. -/
def sturmChanges (negative : Bool) : ℕ → RationalExpressionSyntax σ →
    BoundedPolynomialSyntax σ D → BoundedPolynomialSyntax σ D → RationalExpressionSyntax σ
  | 0, _, _, _ => .constant 0
  | n + 1, previous, p, q => .chooseZero (leading p) (.constant 0)
      (.add (.choosePositive (.neg (.mul previous (endpoint negative p))) (.constant 1) (.constant 0))
        (sturmChanges negative n (endpoint negative p) q (remainder (neg p) q)))

theorem sturmChanges_correct (negative : Bool) (n : ℕ) (previous : RationalExpressionSyntax σ)
    (p q : BoundedPolynomialSyntax σ D) (x : σ → ℝ) :
    (sturmChanges negative n previous p q).eval x =
      (changesAfter (previous.eval x)
        ((sturmSeqFuel n (real p x) (real q x)).map (endpointSign negative)) : ℝ) := by
  induction n generalizing previous p q with
  | zero => simp [sturmChanges, RationalExpressionSyntax.eval, sturmSeqFuel, changesAfter]
  | succ n ih =>
    simp only [sturmChanges, RationalExpressionSyntax.eval, leading_correct]
    by_cases hp : real p x = 0
    · simp [hp, sturmSeqFuel, changesAfter]
    · rw [if_neg (Polynomial.leadingCoeff_ne_zero.mpr hp), sturmSeqFuel, if_neg hp,
        List.map_cons, changesAfter, if_neg (endpointSign_ne_zero negative _ hp)]
      rw [ih, endpoint_correct, remainder_correct, neg_correct, Nat.cast_add]
      by_cases hs : previous.eval x * endpointSign negative (real p x) < 0
      · simp [hs, neg_pos.mpr hs]
      · simp [hs, show ¬0 < -(previous.eval x * endpointSign negative (real p x)) by linarith]

def sturmVariation (p q : BoundedPolynomialSyntax σ D) : RationalExpressionSyntax σ :=
  .add (sturmChanges true (D + 2) (.constant 0) p q)
    (.neg (sturmChanges false (D + 2) (.constant 0) p q))

/-- Exact signed Sturm variation, as a finite executable rational program. -/
theorem sturmVariation_correct (p q : BoundedPolynomialSyntax σ D) (x : σ → ℝ) :
    (sturmVariation p q).eval x = (Sturm.seqVarRSturm (real p x) (real q x) : ℝ) := by
  simp only [sturmVariation, RationalExpressionSyntax.eval, sturmChanges_correct,
    RationalExpressionSyntax.eval, Rat.cast_zero, changesAfter_zero,
    sturmSeqFuel_eq_of_degree_le _ _ (real_degree q x)]
  rw [show endpointSign true = (fun p => (Sturm.sgn_neg_inf p : ℝ)) from rfl,
    show endpointSign false = (fun p => (Sturm.sgn_pos_inf p : ℝ)) from rfl]
  simp [Sturm.seqVarRSturm, Sturm.seqVarR, positiveInfinity_list_map,
    negativeInfinity_list_map, sub_eq_add_neg]

def sturmVariationPositive (p q : BoundedPolynomialSyntax σ D) : PolynomialBooleanSyntax σ :=
  (sturmVariation p q).positiveFormula

theorem sturmVariationPositive_correct (p q : BoundedPolynomialSyntax σ D) (x : σ → ℝ) :
    (sturmVariationPositive p q).eval x = true ↔ 0 < Sturm.seqVarRSturm (real p x) (real q x) := by
  rw [sturmVariationPositive, RationalExpressionSyntax.positiveFormula_correct,
    sturmVariation_correct, Int.cast_pos]

/-- A literal distinct-real-root sign query, evaluated solely by finite coefficient
arithmetic. Both degree bounds are taken from the input storage. -/
def rootQuery {E : ℕ} (H : BoundedPolynomialSyntax σ D) (Q : BoundedPolynomialSyntax σ E) :
    RationalExpressionSyntax σ :=
  sturmVariation (resize (D + E) H) (mul (derivative H) Q)

theorem rootQuery_correct {E : ℕ} (H : BoundedPolynomialSyntax σ D)
    (Q : BoundedPolynomialSyntax σ E) (x : σ → ℝ) :
    (rootQuery H Q).eval x = (tarskiQuery (real H x) (real Q x) : ℝ) := by
  rw [rootQuery, sturmVariation_correct, resize_correct _ (Nat.le_add_right _ _),
    mul_correct, derivative_correct, tarskiQuery_eq_remainder_variation]
  simp

def rootQueryPositive {E : ℕ} (H : BoundedPolynomialSyntax σ D)
    (Q : BoundedPolynomialSyntax σ E) : PolynomialBooleanSyntax σ :=
  (rootQuery H Q).positiveFormula

theorem rootQueryPositive_correct {E : ℕ} (H : BoundedPolynomialSyntax σ D)
    (Q : BoundedPolynomialSyntax σ E) (x : σ → ℝ) :
    (rootQueryPositive H Q).eval x = true ↔ 0 < tarskiQuery (real H x) (real Q x) := by
  rw [rootQueryPositive, RationalExpressionSyntax.positiveFormula_correct, rootQuery_correct]
  exact Rat.cast_pos

end BoundedPolynomialSyntax
end Entropy
