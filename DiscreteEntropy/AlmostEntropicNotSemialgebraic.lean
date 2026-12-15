/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.GMMConeProjection
import DiscreteEntropy.RSUniversalStabilityLower
import DiscreteEntropy.CompactNearLinearObstruction

/-! Unconditional nonsemialgebraicity of the actual closed four-variable
almost-entropic cone, for arbitrary real polynomial coefficients. -/
noncomputable section
open scoped Classical
namespace DiscreteEntropy.GMMCone

theorem steep_projection : ∀ L δ : ℝ, 0 < δ → ∃ z ∈ projection,
    0 < z 0 ∧ z 0 < δ ∧ z 0 ≤ z 1 ∧ z 1 ≤ 1 ∧ L*z 0 < z 1 := by
  intro L δ hδ
  let K : ℝ := max 1 (max L (1/δ))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKL : L ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKδ : 1/δ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK : 0 < K := by linarith
  have hn := RSUniversalStabilityLower.universal_lower K hK.le
  rw [discreteValid_iff] at hn
  push Not at hn
  obtain ⟨h, hh, hlarge⟩ := hn
  have hd : K*error h < deficit h := by
    simpa only [error, add_apply, mul_add] using hlarge
  have he := error_nonneg hh
  have hd0 : 0 < deficit h := lt_of_le_of_lt (mul_nonneg hK.le he) hd
  have hT : 0 < total h := hd0.trans_le
    ((deficit_le_principal hh).trans (principal_bounds hh).2)
  let g := (total h)⁻¹ • h
  have hgCone : g ∈ AlmostEntropicCone := almostEntropicCone_smul hh (by positivity)
  have hgT : total g = 1 := by
    simp only [g, map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hT.ne'
  have hgD : 0 < deficit g := by
    simp only [g, map_smul, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hT) hd0
  have hg : g ∈ normalized := ⟨hgCone, hgT, hgD.le⟩
  have hgd : K*error g < deficit g := by
    have hi := mul_lt_mul_of_pos_left hd (inv_pos.mpr hT)
    simpa only [g, map_smul, smul_eq_mul, mul_left_comm] using hi
  have hge : 0 < error g := by
    have hn := error_nonneg hgCone
    by_contra hbad
    have hz : error g = 0 := le_antisymm (le_of_not_gt hbad) hn
    exact (not_lt_of_ge (deficit_nonpos_of_error_zero hgCone hz)) hgD
  let z := project g
  have hz : z ∈ projection := ⟨g, hg, rfl⟩
  have hx : 0 < z 0 := by change 0 < error g/4; positivity
  have hy : z 1 ≤ 1 := (box_bounds hz).2.2.2
  have hratio : 4*K*z 0 < z 1 := by
    change 4*K*(error g/4) < deficit g
    nlinarith only [hgd]
  have hsmall : z 0 < δ := by
    have hKd : 1 ≤ K*δ := (div_le_iff₀ hδ).mp hKδ
    by_contra hbad
    have hdx : δ ≤ z 0 := le_of_not_gt hbad
    have hm := mul_le_mul_of_nonneg_left hdx hK.le
    nlinarith
  refine ⟨z, hz, hx, hsmall, ?_, hy, ?_⟩
  · have hm := mul_le_mul_of_nonneg_right hK1 hx.le
    nlinarith
  · have hm := mul_le_mul_of_nonneg_right hKL hx.le
    nlinarith [mul_pos hK hx]

theorem projection_not_semialgebraic : ¬ Entropy.IsSemialgebraic projection := by
  exact not_semialgebraic_of_compact_near_linear isCompact_projection
    (fun _ hz => (box_bounds hz).2.2.2) power_upper steep_projection

end DiscreteEntropy.GMMCone

/-- The closed cone of actual finite four-variable entropy profiles admits
no finite Boolean description by polynomial signs with arbitrary real coefficients. -/
theorem DiscreteEntropy.almostEntropicCone_not_semialgebraic :
    ¬ Entropy.IsSemialgebraic DiscreteEntropy.AlmostEntropicCone := by
  intro hs
  exact DiscreteEntropy.GMMCone.projection_not_semialgebraic
    (DiscreteEntropy.GMMCone.semialgebraic_projection hs)
