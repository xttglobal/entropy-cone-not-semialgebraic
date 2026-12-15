/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.EntropyTemplateSyntax
import DiscreteEntropy.FullEntropyProjection

/-! An effective floor for each fixed quantified formula template. The two
natural budgets are computed before any real parameter is supplied. -/
namespace DiscreteEntropy.Template
open Entropy

def atomBudget {σ : Type} (p : QuantifiedPolynomialSyntax σ) : ℕ := count p.eliminate
def outputDegree {σ : Type} (p : QuantifiedPolynomialSyntax σ) : ℕ := degreeBudget p.eliminate
def compiledCost {σ : Type} (p : QuantifiedPolynomialSyntax σ) : ℕ :=
  100*(atomBudget p+1)*(max 1 (outputDegree p)+1)^2

noncomputable section
open Set Metric Approximation

def errorFloor {σ : Type} (p : QuantifiedPolynomialSyntax σ) : ℝ :=
  Real.exp (-Real.exp (Real.exp (compiledCost p)))

theorem errorFloor_pos {σ : Type} (p : QuantifiedPolynomialSyntax σ) : 0 < errorFloor p :=
  Real.exp_pos _

/-- Quantifier alternation is unrestricted and every free parameter is real.
Compactness and nonemptiness concern the resulting approximating set only. -/
theorem quantified_template_gap {κ : Type}
    (p : QuantifiedPolynomialSyntax (Fin 2 ⊕ κ)) (c : κ → ℝ)
    (hcompact : IsCompact (instanceSet p c)) (hne : (instanceSet p c).Nonempty) :
    errorFloor p ≤ hausdorffDist (instanceSet p c) GMMCone.fullProjection := by
  have hh := full_atom_triple_exponential_entropy_gap (atomBudget p) (outputDegree p)
    (instanceSet p c) hcompact hne (instance_has_format p c)
  simpa [errorFloor,compiledCost,Nat.cast_mul,Nat.cast_add,Nat.cast_pow] using hh

theorem quantified_template_recurrence_gap {κ : Type}
    (p : QuantifiedPolynomialSyntax (Fin 2 ⊕ κ)) (c : κ → ℝ)
    (hcompact : IsCompact (instanceSet p c)) (hne : (instanceSet p c).Nonempty) :
    AtomRate.accuracy (atomBudget p) (max 1 (outputDegree p)) ≤
      hausdorffDist (instanceSet p c) GMMCone.fullProjection :=
  full_atom_format_entropy_gap _ _ _ hcompact hne (instance_has_format p c)

theorem quantified_template_complexity_lower {κ : Type}
    (p : QuantifiedPolynomialSyntax (Fin 2 ⊕ κ)) (c : κ → ℝ)
    (hcompact : IsCompact (instanceSet p c)) (hne : (instanceSet p c).Nonempty)
    (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ Real.exp (-Real.exp 1))
    (hclose : hausdorffDist (instanceSet p c) GMMCone.fullProjection ≤ ε) :
    Real.log (Real.log (Real.log ε⁻¹)) ≤ (compiledCost p : ℝ) := by
  have hh := full_atom_complexity_lower (atomBudget p) (outputDegree p)
    (instanceSet p c) hcompact hne (instance_has_format p c) ε hε hsmall hclose
  simpa [compiledCost,Nat.cast_mul,Nat.cast_add,Nat.cast_pow] using hh

/-- The positive number is chosen before every parameter value. This includes
unbounded coefficients and degenerate specializations. -/
theorem fixed_template_uniform_gap {κ : Type}
    (p : QuantifiedPolynomialSyntax (Fin 2 ⊕ κ)) :
    ∃ η : ℝ, 0 < η ∧ ∀ c : κ → ℝ,
      IsCompact (instanceSet p c) → (instanceSet p c).Nonempty →
      η ≤ hausdorffDist (instanceSet p c) GMMCone.fullProjection :=
  ⟨errorFloor p,errorFloor_pos p,quantified_template_gap p⟩

end
end DiscreteEntropy.Template
