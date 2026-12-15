/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.BoundedPolynomialFrontier
import Entropy.QuantifiedPolynomialDecision

/-! Computable format budgets for real-parameter instances of integer
polynomial syntax. Real coefficients can be included as free parameters. -/
open MvPolynomial Set
namespace DiscreteEntropy.Template
open Entropy

def degree {σ : Type} : IntegerPolynomialSyntax σ → ℕ
  | .constant _ => 0
  | .var _ => 1
  | .add p q => max (degree p) (degree q)
  | .mul p q => degree p+degree q
  | .neg p => degree p
  | .pow p k => degree p*k

def count {σ : Type} : PolynomialBooleanSyntax σ → ℕ
  | .truth _ => 1
  | .zero _ => 1
  | .positive _ => 1
  | .and p q => count p+count q
  | .or p q => count p+count q
  | .not p => count p

def degreeBudget {σ : Type} : PolynomialBooleanSyntax σ → ℕ
  | .truth _ => 0
  | .zero p => degree p
  | .positive p => degree p
  | .and p q => max (degreeBudget p) (degreeBudget q)
  | .or p q => max (degreeBudget p) (degreeBudget q)
  | .not p => degreeBudget p

noncomputable section
open scoped Classical
open Approximation

def specialize {κ : Type} (c : κ → ℝ) :
    IntegerPolynomialSyntax (Fin 2 ⊕ κ) → MvPolynomial (Fin 2) ℝ
  | .constant a => C a
  | .var (.inl i) => X i
  | .var (.inr i) => C (c i)
  | .add p q => specialize c p+specialize c q
  | .mul p q => specialize c p*specialize c q
  | .neg p => -specialize c p
  | .pow p k => specialize c p^k

theorem specialize_eval {κ : Type} (c : κ → ℝ)
    (p : IntegerPolynomialSyntax (Fin 2 ⊕ κ)) (z : Plane) :
    eval z (specialize c p)=p.eval (Sum.elim z c) := by
  induction p with
  | constant a => simp [specialize,IntegerPolynomialSyntax.eval]
  | var i => cases i <;> simp [specialize,IntegerPolynomialSyntax.eval]
  | add p q hp hq => simp [specialize,IntegerPolynomialSyntax.eval,hp,hq]
  | mul p q hp hq => simp [specialize,IntegerPolynomialSyntax.eval,hp,hq]
  | neg p hp => simp [specialize,IntegerPolynomialSyntax.eval,hp]
  | pow p k hp => simp [specialize,IntegerPolynomialSyntax.eval,hp]

theorem specialize_degree {κ : Type} (c : κ → ℝ)
    (p : IntegerPolynomialSyntax (Fin 2 ⊕ κ)) :
    (specialize c p).totalDegree ≤ degree p := by
  induction p with
  | constant a => exact le_of_eq (totalDegree_C (a : ℝ))
  | var i => cases i <;> simp [specialize,degree]
  | add p q hp hq => exact (totalDegree_add _ _).trans (max_le_max hp hq)
  | mul p q hp hq => exact (totalDegree_mul _ _).trans (Nat.add_le_add hp hq)
  | neg p hp => simpa [specialize,degree] using hp
  | pow p k hp =>
    simpa only [specialize,degree,Nat.mul_comm] using
      (totalDegree_pow (specialize c p) k).trans (Nat.mul_le_mul_left k hp)

def specializeFormula {κ : Type} (c : κ → ℝ) :
    PolynomialBooleanSyntax (Fin 2 ⊕ κ) → Formula
  | .truth true => .zero 0
  | .truth false => .positive 0
  | .zero p => .zero (specialize c p)
  | .positive p => .positive (specialize c p)
  | .and p q => .compl (.union (.compl (specializeFormula c p)) (.compl (specializeFormula c q)))
  | .or p q => .union (specializeFormula c p) (specializeFormula c q)
  | .not p => .compl (specializeFormula c p)

theorem specializeFormula_correct {κ : Type} (c : κ → ℝ)
    (p : PolynomialBooleanSyntax (Fin 2 ⊕ κ)) (z : Plane) :
    z ∈ (specializeFormula c p).realize ↔ p.eval (Sum.elim z c)=true := by
  induction p with
  | truth b => cases b <;> simp [specializeFormula,Formula.realize,PolynomialBooleanSyntax.eval]
  | zero p => simp [specializeFormula,Formula.realize,PolynomialBooleanSyntax.eval,specialize_eval]
  | positive p => simp [specializeFormula,Formula.realize,PolynomialBooleanSyntax.eval,specialize_eval]
  | and p q hp hq => simp [specializeFormula,Formula.realize,PolynomialBooleanSyntax.eval,← hp,← hq]
  | or p q hp hq => simp [specializeFormula,Formula.realize,PolynomialBooleanSyntax.eval,← hp,← hq]
  | not p hp => simp [specializeFormula,Formula.realize,PolynomialBooleanSyntax.not_true_correct,← hp]

theorem specializeFormula_count {κ : Type} (c : κ → ℝ)
    (p : PolynomialBooleanSyntax (Fin 2 ⊕ κ)) :
    (specializeFormula c p).atoms.card ≤ count p := by
  induction p with
  | truth b => cases b <;> simp [specializeFormula,Formula.atoms,count]
  | zero p => simp [specializeFormula,Formula.atoms,count]
  | positive p => simp [specializeFormula,Formula.atoms,count]
  | and p q hp hq => exact (Finset.card_union_le _ _).trans (Nat.add_le_add hp hq)
  | or p q hp hq => exact (Finset.card_union_le _ _).trans (Nat.add_le_add hp hq)
  | not p hp => exact hp

theorem specializeFormula_degree {κ : Type} (c : κ → ℝ)
    (p : PolynomialBooleanSyntax (Fin 2 ⊕ κ)) :
    ∀ P ∈ (specializeFormula c p).atoms, P.totalDegree ≤ degreeBudget p := by
  induction p with
  | truth b => cases b <;> simp [specializeFormula,Formula.atoms,degreeBudget]
  | zero p => simpa [specializeFormula,Formula.atoms,degreeBudget] using specialize_degree c p
  | positive p => simpa [specializeFormula,Formula.atoms,degreeBudget] using specialize_degree c p
  | and p q hp hq | or p q hp hq =>
    intro P hP
    rcases Finset.mem_union.mp hP with hP | hP
    · exact (hp P hP).trans (le_max_left _ _)
    · exact (hq P hP).trans (le_max_right _ _)
  | not p hp => exact hp

def instanceSet {κ : Type} (p : QuantifiedPolynomialSyntax (Fin 2 ⊕ κ))
    (c : κ → ℝ) : Set Plane := {z | p.Holds (Sum.elim z c)}

theorem instance_has_format {κ : Type}
    (p : QuantifiedPolynomialSyntax (Fin 2 ⊕ κ)) (c : κ → ℝ) :
    HasFormat (count p.eliminate) (degreeBudget p.eliminate) (instanceSet p c) := by
  refine ⟨specializeFormula c p.eliminate,?_,specializeFormula_count c p.eliminate,
    specializeFormula_degree c p.eliminate⟩
  ext z
  rw [specializeFormula_correct,QuantifiedPolynomialSyntax.eliminate_correct]
  rfl

end
end DiscreteEntropy.Template
