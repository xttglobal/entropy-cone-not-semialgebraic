/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.BoundedPolynomialFrontier
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A positive Hausdorff approximation floor for every fixed degree and
number of polynomial constraints, for the actual normalized entropy projection. -/
noncomputable section
open Set Metric MvPolynomial
namespace DiscreteEntropy.Approximation

abbrev PolySpace (D : ℕ) := restrictTotalDegree (Fin 2) ℝ D
abbrev Coefficients (D : ℕ) := Fin (Module.finrank ℝ (PolySpace D)) → ℝ

def polynomial (D : ℕ) (c : Coefficients D) : MvPolynomial (Fin 2) ℝ :=
  ((Module.finBasis ℝ (PolySpace D)).equivFun.symm c).val

theorem polynomial_injective (D : ℕ) : Function.Injective (polynomial D) := by
  intro a b h
  exact (Module.finBasis ℝ (PolySpace D)).equivFun.symm.injective (Subtype.ext h)

@[simp] theorem polynomial_zero (D : ℕ) : polynomial D 0 = 0 := by
  simp [polynomial]

@[simp] theorem polynomial_smul (D : ℕ) (r : ℝ) (c : Coefficients D) :
    polynomial D (r • c) = r • polynomial D c := by
  simp [polynomial]

theorem eval_polynomial (D : ℕ) (c : Coefficients D) (z : Plane) :
    eval z (polynomial D c) =
      ∑ i, c i * eval z ((Module.finBasis ℝ (PolySpace D)) i).val := by
  simp [polynomial, Module.Basis.equivFun_symm_apply, map_sum]

theorem continuous_polynomial_eval (D : ℕ) :
    Continuous (fun q : Coefficients D × Plane => eval q.2 (polynomial D q.1)) := by
  simp_rw [eval_polynomial]
  exact continuous_finsetSum _ (fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul
      ((MvPolynomial.continuous_eval _).comp continuous_snd))

theorem projection_nonempty : GMMCone.projection.Nonempty := by
  obtain ⟨z, hz, _⟩ := GMMCone.steep_projection 1 1 zero_lt_one
  exact ⟨z, hz⟩

/-- Even allowing arbitrary equations, a fixed degree cannot support
frontiers of arbitrarily accurate compact approximations. -/
theorem bounded_frontier_degree_gap (D : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ A : Set Plane, IsCompact A → A.Nonempty →
      (∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ D ∧
        ∀ z ∈ frontier A, eval z P = 0) →
      ε ≤ hausdorffDist A GMMCone.projection := by
  obtain ⟨ε, hε, hgap⟩ := compact_family_gap GMMCone.isCompact_projection
    projection_nonempty (isCompact_sphere (0 : Coefficients D) 1)
    (continuous_polynomial_eval D) (fun c hc => by
      apply projection_frontier_not_algebraic (polynomial D c)
      intro hz
      have hc0 : c = 0 := (polynomial_injective D) (hz.trans (polynomial_zero D).symm)
      simp [hc0] at hc)
  refine ⟨ε, hε, ?_⟩
  intro A hA ha hcert
  obtain ⟨P, hP, hD, hz⟩ := hcert
  let v : PolySpace D := ⟨P, (mem_restrictTotalDegree (Fin 2) D P).mpr hD⟩
  let c := (Module.finBasis ℝ (PolySpace D)).equivFun v
  have hpc : polynomial D c = P := by simp [polynomial, c, v]
  have hc : c ≠ 0 := by intro h; apply hP; rw [← hpc, h, polynomial_zero]
  have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  apply hgap A hA ha
  refine ⟨‖c‖⁻¹ • c, ?_, ?_⟩
  · simp only [mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hn
  · intro z hza
    simp [polynomial_smul, hpc, hz z hza]

/-- For each algebraic format budget, a positive error floor holds uniformly
over all real coefficients and all finite Boolean combinations. -/
theorem bounded_format_entropy_gap (s d : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ A : Set Plane, IsCompact A → A.Nonempty →
      HasFormat s d A → ε ≤ hausdorffDist A GMMCone.projection := by
  obtain ⟨ε, hε, hgap⟩ := bounded_frontier_degree_gap (s*d)
  exact ⟨ε, hε, fun A hA ha h => hgap A hA ha h.frontier_polynomial⟩

end DiscreteEntropy.Approximation
