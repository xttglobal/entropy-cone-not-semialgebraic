/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.EntropyLocalizedTemplates
import DiscreteEntropy.QECostInput

/-! Explicit input-budget bounds for existential descriptions, including
the entire fifteen-coordinate base and unbounded quantified fibres. -/
namespace DiscreteEntropy.Template.Localized
open Entropy

def planeRows (s d k : ℕ) : ℕ := (QECost.planeBudget s d k+2)^3
def baseRows (s d k : ℕ) : ℕ := (QECost.baseBudget s d k+2)^3

theorem rows_le_size {σ : Type} (p : QuantifiedPolynomialSyntax σ)
    (B : ℕ) (hB : QECost.formulaSize p.eliminate≤B) : rows p≤(B+2)^3 := by
  have hc := (QECost.count_le_formulaSize p.eliminate).trans hB
  have hd := (QECost.degreeBudget_le_formulaSize p.eliminate).trans hB
  have hpos := (QECost.formulaSize_pos p.eliminate).trans_le hB
  unfold rows Approximation.FactorialRate.rows atomBudget outputDegree Approximation.Separated.count
  calc
    _≤(B+2)*(B+2)^2 := by gcongr <;> omega
    _=(B+2)^3 := by ring

theorem plane_rows_le (s d k : ℕ) : rows (universalTemplate 2 s d k)≤planeRows s d k :=
  rows_le_size _ _ (QECost.planeBudget_bounds s d k)

theorem base_rows_le (s d k : ℕ) : rows (imageTemplate (universalTemplate 15 s d k))≤baseRows s d k :=
  rows_le_size _ _ (QECost.baseBudget_bounds s d k)

noncomputable section
open Set Metric Approximation

/-- All constants precede the real polynomial family and Boolean acceptance
function in HasLiftedFormat. No fibre boundedness assumption occurs. -/
theorem plane_explicit_lifted_gap (s d k : ℕ) (E : Set Plane)
    (hE : IsCompact E) (hne : E.Nonempty) (hf : HasLiftedFormat 2 s d k E) :
    Real.exp (-Real.exp (Approximation.Localized.cost (planeRows s d k)))≤
      hausdorffDist E GMMCone.fullProjection := by
  obtain ⟨c,rfl⟩ := lifted_format_representation hf
  exact (Approximation.Localized.floor_antitone (plane_rows_le s d k)).trans
    (quantified_template_gap (universalTemplate 2 s d k) c hE hne)

theorem base_explicit_lifted_gap (s d k : ℕ) (E : Set (Fin 15 → ℝ))
    (hE : IsCompact E) (hne : E.Nonempty) (hf : HasLiftedFormat 15 s d k E) :
    Real.exp (-Real.exp (Approximation.Localized.cost (baseRows s d k)))/16≤
      hausdorffDist E GMMCone.fullNormalized := by
  obtain ⟨c,rfl⟩ := lifted_format_representation hf
  exact (div_le_div_of_nonneg_right
    (Approximation.Localized.floor_antitone (base_rows_le s d k)) (by norm_num)).trans
    (full_base_template_gap (universalTemplate 15 s d k) c hE hne)

theorem plane_explicit_lifted_complexity (s d k : ℕ) (E : Set Plane)
    (hE : IsCompact E) (hne : E.Nonempty) (hf : HasLiftedFormat 2 s d k E)
    (ε : ℝ) (hε : 0<ε) (hsmall : ε≤Real.exp (-1))
    (hclose : hausdorffDist E GMMCone.fullProjection≤ε) :
    Real.log (Real.log ε⁻¹)≤Approximation.Localized.cost (planeRows s d k) :=
  Approximation.Localized.inverse_of_floor _ ε hε hsmall
    ((plane_explicit_lifted_gap s d k E hE hne hf).trans hclose)

theorem base_explicit_lifted_complexity (s d k : ℕ) (E : Set (Fin 15 → ℝ))
    (hE : IsCompact E) (hne : E.Nonempty) (hf : HasLiftedFormat 15 s d k E)
    (ε : ℝ) (hε : 0<ε) (hsmall : 16*ε≤Real.exp (-1))
    (hclose : hausdorffDist E GMMCone.fullNormalized≤ε) :
    Real.log (Real.log (16*ε)⁻¹)≤Approximation.Localized.cost (baseRows s d k) := by
  have hh := (base_explicit_lifted_gap s d k E hE hne hf).trans hclose
  apply Approximation.Localized.inverse_of_floor _ (16*ε) (by positivity) hsmall
  linarith only [hh]

end
end DiscreteEntropy.Template.Localized
