/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.RSQuantitativeWitness

/-! Logarithmic coordinates of the actual entropy boundary witnesses.
These quantitative estimates prepare separated polynomial evaluations. -/
noncomputable section
namespace DiscreteEntropy.Approximation.Separated

def height (z : Fin 2 → ℝ) : ℝ := -Real.log (z 0)
def tilt (z : Fin 2 → ℝ) : ℝ := Real.log (z 1/z 0)

theorem boundary_log_bounds (R : ℕ) (hR : 1 ≤ R) :
    ∃ z ∈ GMMCone.projection, z ∈ frontier GMMCone.projection ∧
      ((2 : ℝ)^(4096*R*R))⁻¹ ≤ z 0 ∧ 0 < z 0 ∧
      z 0 ≤ z 1 ∧ z 1 ≤ 1 ∧
      0 ≤ height z ∧ height z ≤ 4096*(R : ℝ)^2 ∧
      (R : ℝ)/10-3 ≤ height z ∧
      0 ≤ tilt z ∧ Real.log (R : ℝ) ≤ tilt z ∧
      tilt z ≤ 16+2*Real.log (R : ℝ) := by
  obtain ⟨z,hz,hfront,hbeta,hx,hxy,hy,hs⟩ :=
    RSQuantitative.effective_steep_frontier R hR
  have hr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hr0 : (0 : ℝ) < R := by linarith
  have hy0 : 0 < z 1 := hx.trans_le hxy
  have hx1 := hxy.trans hy
  have hlog2 : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have ha0 : 0 ≤ height z := by
    dsimp [height]
    exact neg_nonneg.mpr (Real.log_nonpos hx.le hx1)
  have ha : height z ≤ 4096*(R : ℝ)^2 := by
    have hh := Real.log_le_log (by positivity : 0 < ((2 : ℝ)^(4096*R*R))⁻¹) hbeta
    rw [Real.log_inv,Real.log_pow] at hh
    push_cast at hh
    have hp := mul_le_mul_of_nonneg_left hlog2 (by positivity : 0 ≤ 4096*(R : ℝ)*R)
    dsimp [height]
    nlinarith only [hh,hp]
  have hlogc : Real.log (Real.exp 1+1) ≤ 3 := by
    have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.exp 1+1)
    linarith [Real.exp_one_lt_three]
  have hupper : z 1/z 0 ≤ 10*(3+height z) := by
    apply (div_le_iff₀ hx).mpr
    have hh := GMMCone.logarithmic_projection hz hx
    rw [Real.log_div (by positivity) hx.ne'] at hh
    have hp := mul_le_mul_of_nonneg_left hlogc (by positivity : 0 ≤ 10*z 0)
    dsimp [height]
    nlinarith only [hh,hp]
  have hratio : (R : ℝ) ≤ z 1/z 0 := (le_div_iff₀ hx).mpr hs.le
  have hlower : (R : ℝ)/10-3 ≤ height z := by linarith only [hratio,hupper]
  have hb0 : 0 ≤ tilt z := Real.log_nonneg (by
    apply (le_div_iff₀ hx).mpr
    simpa using hxy)
  have hb : Real.log (R : ℝ) ≤ tilt z := Real.log_le_log hr0 hratio
  have hratio_upper : z 1/z 0 ≤ 65536*(R : ℝ)^2 := by
    have hr2 : (1 : ℝ) ≤ (R : ℝ)^2 := by nlinarith only [hr]
    nlinarith only [hupper,ha,hr2]
  have htilt : tilt z ≤ 16+2*Real.log (R : ℝ) := by
    have hh := Real.log_le_log (div_pos hy0 hx) hratio_upper
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hh
    have hc : Real.log (65536 : ℝ) ≤ 16 := by
      have he : (65536 : ℝ) = 2^16 := by norm_num
      rw [he,Real.log_pow]
      norm_num
      linarith
    dsimp [tilt]
    linarith only [hh,hc]
  exact ⟨z,hz,hfront,hbeta,hx,hxy,hy,ha0,ha,hlower,hb0,hb,htilt⟩

end DiscreteEntropy.Approximation.Separated
