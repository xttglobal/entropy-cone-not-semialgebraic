/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.FiniteCommonPadding

/-! Uniform per-error stability upper from the checked discrete linear family.
This statement permits arbitrary actual almost-entropic points. -/
noncomputable section
open scoped Classical
namespace DiscreteEntropy.Stability
open GMMCone

theorem uniform_error_upper {h : Fin 15 → ℝ} (hh : h ∈ AlmostEntropicCone)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : 0 < principal h)
    (he : ∀ i, errorAt i h ≤ ε*principal h) :
    deficit h/principal h ≤ 10*ε*Real.log ((Real.exp 1+1)/ε) := by
  have hJ : error h ≤ 4*ε*principal h := by
    have h0 := he 0
    have h1 := he 1
    have h2 := he 2
    have h3 := he 3
    change conditionalMutualInformation {2} {0} {1} h ≤ ε*principal h at h0
    change conditionalMutualInformation {2} {1} {0} h ≤ ε*principal h at h1
    change conditionalMutualInformation {3} {0} {1} h ≤ ε*principal h at h2
    change conditionalMutualInformation {3} {1} {0} h ≤ ε*principal h at h3
    simp only [error,penaltyA,penaltyB,_root_.add_apply]
    linarith only [h0,h1,h2,h3]
  have hJ0 := error_nonneg hh
  let L := Real.log ε⁻¹
  have hL0 : 0 ≤ L := Real.log_nonneg ((one_le_inv₀ hε).mpr hε1)
  have hlog2 : (1/2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let t := L/Real.log 2
  let n := Nat.ceil t
  have ht : 0 ≤ t := div_nonneg hL0 hlog2pos.le
  have hnt : t ≤ (n : ℝ) := Nat.le_ceil t
  have htn : (n : ℝ) ≤ t+1 := (Nat.ceil_lt_add_one ht).le
  have htupper : t ≤ 2*L := by
    apply (div_le_iff₀ hlog2pos).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hlog2 hL0]
  have hnupper : (n : ℝ) ≤ 2*L+1 := by linarith only [htn,htupper]
  have hp : (0 : ℝ) < 2^n := pow_pos (by norm_num) n
  have hp1 : (1 : ℝ) ≤ 2^n := by
    have := Indexed.SumIngleton.power_lower n
    linarith only [this,Nat.cast_nonneg (α := ℝ) n]
  have hpower : ε⁻¹ ≤ (2 : ℝ)^n := by
    apply (Real.log_le_log_iff (inv_pos.mpr hε) hp).mp
    rw [Real.log_pow]
    exact (div_le_iff₀ hlog2pos).mp hnt
  have hepower : (1 : ℝ) ≤ ε*(2 : ℝ)^n := by
    have hi := mul_le_mul_of_nonneg_left hpower hε.le
    simpa only [mul_inv_cancel₀ hε.ne'] using hi
  have ha : decode15 h ∈ Indexed.AlmostEntropic (Fin 4) := by
    simpa only [Indexed.almostEntropic_fin4_eq] using (decode15_mem_iff h).mpr hh
  have hi := Indexed.SumIngleton.family_equal_coeff ha n {0} {1} {2} {3} {2} {3}
  rw [indexed_ing,indexed_error,indexed_cmi,cmi_empty] at hi
  change 0 ≤ (2 : ℝ)^n*(-deficit h+-deficit h)+2*principal h+
    (((n : ℝ)-1)*(2 : ℝ)^n+1)*error h at hi
  have hcoef : (((n : ℝ)-1)*(2 : ℝ)^n+1)*error h ≤
      (n : ℝ)*(2 : ℝ)^n*error h := by
    nlinarith only [mul_le_mul_of_nonneg_right hp1 hJ0]
  have hJscaled := mul_le_mul_of_nonneg_left hJ
    (mul_nonneg (Nat.cast_nonneg n) hp.le)
  have hMscaled := mul_le_mul_of_nonneg_right hepower hM.le
  have hfirst : deficit h ≤ ε*principal h*(1+2*(n : ℝ)) := by
    apply (mul_le_mul_iff_of_pos_left hp).mp
    nlinarith only [hi,hcoef,hJscaled,hMscaled]
  have hlog : 1+L ≤ Real.log ((Real.exp 1+1)/ε) := by
    have hhlog := Real.log_le_log (Real.exp_pos 1)
      (show Real.exp 1 ≤ Real.exp 1+1 by linarith)
    rw [Real.log_exp] at hhlog
    rw [Real.log_div (by positivity) hε.ne']
    dsimp [L]
    rw [Real.log_inv]
    linarith only [hhlog]
  apply (div_le_iff₀ hM).mpr
  have hcoefficient : 1+2*(n : ℝ) ≤ 10*Real.log ((Real.exp 1+1)/ε) := by
    linarith only [hnupper,hL0,hlog]
  have hs := mul_le_mul_of_nonneg_left hcoefficient (mul_nonneg hε.le hM.le)
  nlinarith only [hfirst,hs]

end DiscreteEntropy.Stability
