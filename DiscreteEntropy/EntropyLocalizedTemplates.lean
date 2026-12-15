/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.EntropyLocalizedFullProjection
import DiscreteEntropy.EntropyTemplateProjection

/-! The localized complexity floor for arbitrary quantified templates and
the actual fifteen-coordinate normalized entropy base. -/
noncomputable section
namespace DiscreteEntropy.Approximation.Localized

def cost (m : ℕ) : ℝ := 1000*(m : ℝ)*Real.log ((m : ℝ)+2)

theorem cost_mono {a b : ℕ} (hab : a≤b) : cost a≤cost b := by
  have habR : (a : ℝ)≤b := by exact_mod_cast hab
  have hlog := Real.log_le_log (by positivity : 0<(a : ℝ)+2)
    (show (a : ℝ)+2≤(b : ℝ)+2 by linarith only [habR])
  have hlog0 : 0≤Real.log ((a : ℝ)+2) := Real.log_nonneg
    (by linarith only [Nat.cast_nonneg a (α := ℝ)])
  unfold cost
  exact mul_le_mul (by gcongr) hlog hlog0 (by positivity)

theorem floor_antitone {a b : ℕ} (hab : a≤b) :
    Real.exp (-Real.exp (cost b))≤Real.exp (-Real.exp (cost a)) :=
  Real.exp_le_exp.mpr (neg_le_neg (Real.exp_le_exp.mpr (cost_mono hab)))

theorem inverse_of_floor (K ε : ℝ) (hε : 0<ε) (hsmall : ε≤Real.exp (-1))
    (hfloor : Real.exp (-Real.exp K)≤ε) : Real.log (Real.log ε⁻¹)≤K := by
  have hlo := Real.log_le_log (Real.exp_pos _) hfloor
  rw [Real.log_exp] at hlo
  have hhi := Real.log_le_log hε hsmall
  rw [Real.log_exp] at hhi
  have hp : 0<Real.log ε⁻¹ := by rw [Real.log_inv]; linarith only [hhi]
  have hu : Real.log ε⁻¹≤Real.exp K := by rw [Real.log_inv]; linarith only [hlo]
  have hh := Real.log_le_log hp hu
  rwa [Real.log_exp] at hh

end DiscreteEntropy.Approximation.Localized
namespace DiscreteEntropy.Template.Localized
open Entropy Set Metric Approximation

def rows {σ : Type} (p : QuantifiedPolynomialSyntax σ) : ℕ :=
  FactorialRate.rows (atomBudget p) (max 1 (outputDegree p))

def errorFloor {σ : Type} (p : QuantifiedPolynomialSyntax σ) : ℝ :=
  Real.exp (-Real.exp (Approximation.Localized.cost (rows p)))

theorem errorFloor_pos {σ : Type} (p : QuantifiedPolynomialSyntax σ) :
    0<errorFloor p := Real.exp_pos _

/-- The template and its row budget are fixed before all real parameters.
Quantifier alternation is arbitrary; only the output set must be compact. -/
theorem quantified_template_gap {κ : Type}
    (p : QuantifiedPolynomialSyntax (Fin 2 ⊕ κ)) (c : κ → ℝ)
    (hE : IsCompact (instanceSet p c)) (hne : (instanceSet p c).Nonempty) :
    errorFloor p≤hausdorffDist (instanceSet p c) GMMCone.fullProjection := by
  exact localized_full_double_exponential_entropy_gap (atomBudget p) (outputDegree p)
    (instanceSet p c) hE hne (instance_has_format p c)

theorem quantified_template_complexity {κ : Type}
    (p : QuantifiedPolynomialSyntax (Fin 2 ⊕ κ)) (c : κ → ℝ)
    (hE : IsCompact (instanceSet p c)) (hne : (instanceSet p c).Nonempty)
    (ε : ℝ) (hε : 0<ε) (hsmall : ε≤Real.exp (-1))
    (hclose : hausdorffDist (instanceSet p c) GMMCone.fullProjection≤ε) :
    Real.log (Real.log ε⁻¹)≤Approximation.Localized.cost (rows p) :=
  Approximation.Localized.inverse_of_floor _ ε hε hsmall
    ((quantified_template_gap p c hE hne).trans hclose)

theorem full_base_template_gap {κ : Type}
    (p : QuantifiedPolynomialSyntax (Fin 15 ⊕ κ)) (c : κ → ℝ)
    (hE : IsCompact {h | p.Holds (Sum.elim h c)})
    (hne : ({h | p.Holds (Sum.elim h c)} : Set (Fin 15 → ℝ)).Nonempty) :
    errorFloor (imageTemplate p)/16≤
      hausdorffDist {h | p.Holds (Sum.elim h c)} GMMCone.fullNormalized := by
  have him : instanceSet (imageTemplate p) (parameters c projectionCoefficients)=
      GMMCone.project '' {h | p.Holds (Sum.elim h c)} := by
    rw [imageTemplate_correct]
    simp_rw [projectionCoefficients_apply]
  have hh := quantified_template_gap (imageTemplate p) (parameters c projectionCoefficients)
    (by rw [him]; exact hE.image GMMCone.continuous_project) (by rw [him]; exact hne.image _)
  rw [him] at hh
  have hu := project_hausdorff_bound _ hE hne
  linarith only [hh,hu]

theorem full_base_template_complexity {κ : Type}
    (p : QuantifiedPolynomialSyntax (Fin 15 ⊕ κ)) (c : κ → ℝ)
    (hE : IsCompact {h | p.Holds (Sum.elim h c)})
    (hne : ({h | p.Holds (Sum.elim h c)} : Set (Fin 15 → ℝ)).Nonempty)
    (ε : ℝ) (hε : 0<ε) (hsmall : 16*ε≤Real.exp (-1))
    (hclose : hausdorffDist {h | p.Holds (Sum.elim h c)} GMMCone.fullNormalized≤ε) :
    Real.log (Real.log (16*ε)⁻¹)≤Approximation.Localized.cost (rows (imageTemplate p)) := by
  have hh := (full_base_template_gap p c hE hne).trans hclose
  apply Approximation.Localized.inverse_of_floor _ (16*ε) (by positivity) hsmall
  change errorFloor (imageTemplate p)≤16*ε
  linarith only [hh]

theorem fixed_template_uniform_gap {κ : Type}
    (p : QuantifiedPolynomialSyntax (Fin 15 ⊕ κ)) :
    ∃ η : ℝ, 0<η ∧ ∀ c : κ → ℝ,
      IsCompact {h | p.Holds (Sum.elim h c)} →
      ({h | p.Holds (Sum.elim h c)} : Set (Fin 15 → ℝ)).Nonempty →
      η≤hausdorffDist {h | p.Holds (Sum.elim h c)} GMMCone.fullNormalized :=
  ⟨errorFloor (imageTemplate p)/16,div_pos (errorFloor_pos _) (by norm_num),
    full_base_template_gap p⟩

end DiscreteEntropy.Template.Localized
