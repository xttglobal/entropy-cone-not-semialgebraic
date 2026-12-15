/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.AlgebraicApproximation
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.NNNorm

/-! Uniform boundary transfer for Hausdorff approximation of a convex target.
The approximating set itself need not be convex or have nonempty interior. -/
noncomputable section
open Set Metric
namespace DiscreteEntropy.Approximation

theorem positive_unit_direction (f : Plane →L[ℝ] ℝ) (hf : f ≠ 0) :
    ∃ v : Plane, ‖v‖ < 1 ∧ ‖f‖/2 < f v := by
  have hn : 0 < ‖f‖ := norm_pos_iff.mpr hf
  obtain ⟨v,hv,hfv⟩ := f.exists_lt_apply_of_lt_opNorm (show ‖f‖/2 < ‖f‖ by linarith)
  by_cases hp : 0 ≤ f v
  · exact ⟨v,hv,by simpa [Real.norm_eq_abs,abs_of_nonneg hp] using hfv⟩
  · refine ⟨-v,by simpa using hv,?_⟩
    simpa [Real.norm_eq_abs,abs_of_neg (lt_of_not_ge hp)] using hfv

/-- Every target boundary point lies within `6*ε` of the approximant's
boundary, uniformly in the target point. -/
theorem frontier_near_of_close {S A : Set Plane} (hS : IsClosed S)
    (hc : Convex ℝ S) (hA : IsClosed A) {ε : ℝ} (hε : 0 < ε)
    (hclose : Close A S ε) {z : Plane} (hz : z ∈ frontier S) :
    ∃ w ∈ frontier A, dist w z < 6*ε := by
  have hzS : z ∈ S := hS.closure_eq ▸ frontier_subset_closure hz
  have hzC : z ∈ closure Sᶜ := by
    rw [frontier_eq_closure_inter_closure] at hz
    exact hz.2
  obtain ⟨b0,hb0,hzb0⟩ := Metric.mem_closure_iff.mp hzC ε hε
  obtain ⟨f,u,hfS,hfb⟩ := geometric_hahn_banach_closed_point hc hS hb0
  have hf : f ≠ 0 := by
    intro hf
    have hh := hfS z hzS
    simp only [hf,zero_apply] at hh hfb
    linarith
  have hnf : 0 < ‖f‖ := norm_pos_iff.mpr hf
  obtain ⟨v,hv,hfv⟩ := positive_unit_direction f hf
  let b := b0+(4*ε) • v
  have hbA : b ∉ A := by
    intro hb
    obtain ⟨s,hs,hbs⟩ := hclose.1 b hb
    have hfs := hfS s hs
    have hupper := f.dist_le_opNorm b s
    have habs : f b-f s ≤ dist (f b) (f s) := by
      rw [Real.dist_eq]; exact le_abs_self _
    have hupper' := mul_lt_mul_of_pos_left hbs hnf
    have hvalue : f b = f b0+4*ε*f v := by simp [b]
    have hlower := mul_lt_mul_of_pos_left hfv (show 0 < 4*ε by positivity)
    nlinarith
  obtain ⟨a,ha,hza⟩ := hclose.2 z hzS
  have har : a ∈ ball z (6*ε) := by
    rw [mem_ball,dist_comm]
    linarith
  have hbr : b ∈ ball z (6*ε) := by
    have hdist : dist b b0 = 4*ε*‖v‖ := by
      simp [b,dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_pos hε]
    have htri := dist_triangle b b0 z
    have hb0z : dist b0 z < ε := by simpa only [dist_comm] using hzb0
    have hh := mul_lt_mul_of_pos_left hv (show 0 < 4*ε by positivity)
    rw [mem_ball]
    nlinarith
  obtain ⟨w,hw,hwA⟩ := exists_frontier_in_ball hA ha har hbA hbr
  exact ⟨w,hwA,hw⟩

end DiscreteEntropy.Approximation

namespace DiscreteEntropy.GMMCone

theorem convex_normalized : Convex ℝ normalized := by
  intro h hh g hg a b ha hb hab
  refine ⟨convex_almostEntropicCone hh.1 hg.1 ha hb hab,?_,?_⟩
  · simp only [map_add,map_smul,smul_eq_mul,hh.2.1,hg.2.1,mul_one]
    exact hab
  · simp only [map_add,map_smul,smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hh.2.2) (mul_nonneg hb hg.2.2)

theorem convex_projection : Convex ℝ projection := by
  intro z hz w hw a b ha hb hab
  obtain ⟨h,hh,rfl⟩ := hz
  obtain ⟨g,hg,rfl⟩ := hw
  refine ⟨a • h+b • g,convex_normalized hh hg ha hb hab,?_⟩
  ext i
  fin_cases i <;> simp [project,map_add,map_smul,smul_eq_mul] <;> ring

end DiscreteEntropy.GMMCone
