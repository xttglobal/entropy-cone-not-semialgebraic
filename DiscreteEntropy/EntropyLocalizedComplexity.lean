/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.EntropyLocalizedRate
import DiscreteEntropy.EntropyComplexityLaw

/-! A double-exponential, coefficient-uniform floor for Boolean polynomial
approximants, obtained from the unconditional localized-sphere construction.
This is a necessary complexity bound, not a matching approximation rate. -/
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
namespace DiscreteEntropy.Approximation
open Metric

namespace FactorialRate

theorem log_accuracy_identity (s D : ℕ) (hD : 1≤D) :
    -Real.log (accuracy s D)=(D : ℝ)*exponent s D+
      Real.log (128*(Rate.lip D : ℝ)) := by
  have hl : (0 : ℝ)<Rate.lip D := by exact_mod_cast Rate.lip_pos D hD
  rw [accuracy,Real.log_div (margin_pos s D).ne' (by positivity),
    margin,Real.log_pow,beta,Real.log_exp]
  ring

theorem double_exponential_floor (s D : ℕ) (hD : 1≤D) :
    Real.exp (-Real.exp (1000*(rows s D : ℝ)*Real.log ((rows s D : ℝ)+2)))≤accuracy s D := by
  let M : ℝ := rows s D
  let N : ℝ := Separated.count D
  let R : ℝ := slope D (rows s D)
  have hn : 1≤N := by dsimp only [N]; exact_mod_cast Separated.count_pos D
  have hnmNat : Separated.count D≤rows s D := by
    rw [rows,Nat.add_mul,one_mul]; omega
  have hnm : N≤M := by dsimp only [N,M]; exact_mod_cast hnmNat
  have hm : 1≤M := hn.trans hnm
  have hm0 : 0<M := by linarith only [hm]
  have hr : 1≤R := by dsimp only [R]; exact_mod_cast slope_pos D (rows s D)
  have hr0 : 0<R := by linarith only [hr]
  have hd : (1 : ℝ)≤D := by exact_mod_cast hD
  have hdn : (D : ℝ)≤N := by
    dsimp only [N,Separated.count]; push_cast; nlinarith
  have hdm := hdn.trans hnm
  have hl2 : Real.log 2≤1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)
    linarith only [hh]
  have hH : (heightFactor D : ℝ)≤32768*M := by
    unfold heightFactor
    push_cast
    change 512*(51+4*(D : ℝ)+4*N)≤_
    linarith only [hm,hdm,hnm]
  have hcost : -Real.log (accuracy s D)≤65536*M^2*R*(M+1)^2 := by
    rw [log_accuracy_identity s D hD]
    have hh0 := Separated.log_denominator_le D hD
    change Real.log (128*(Rate.lip D : ℝ))≤10*N at hh0
    have hh : Real.log (128*(Rate.lip D : ℝ))≤10*M := by linarith only [hh0,hnm]
    have hDH : (D : ℝ)*(heightFactor D : ℝ)≤32768*M^2 := by
      have hh := mul_le_mul hdm hH (by positivity) hm0.le
      nlinarith only [hh]
    have hmain := mul_le_mul_of_nonneg_right hDH
      (show 0≤R*(M+1)^2 by positivity)
    have hsq : 1≤(M+1)^2 := by nlinarith only [hm]
    have hp : 1≤R*(M+1)^2 := by nlinarith only [mul_le_mul hr hsq (by norm_num) hr0.le]
    have hm2 : M≤M^2 := by nlinarith only [hm]
    have hrest := mul_le_mul_of_nonneg_left hp (show 0≤M^2 by positivity)
    change (D : ℝ)*((heightFactor D : ℝ)*R*(M+1)^2)+_≤_
    nlinarith only [hh,hmain,hm2,hrest]
  have hfac : Real.log (factor D : ℝ)≤48+8*Real.log (M+1) := by
    have hdlog := Real.log_le_log (by positivity : 0<(D : ℝ)+1)
      (show (D : ℝ)+1≤M+1 by linarith only [hdm])
    have hnlog := Real.log_le_log (by positivity : 0<N+1)
      (show N+1≤M+1 by linarith only [hnm])
    unfold factor
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow,Nat.cast_ofNat]
    have hc : Real.log (281474976710656 : ℝ)=48*Real.log 2 := by
      rw [show (281474976710656 : ℝ)=(2 : ℝ)^48 by norm_num,Real.log_pow]
      norm_num
    rw [hc]
    change 48*Real.log 2+4*Real.log ((D : ℝ)+1)+4*Real.log (N+1)≤_
    linarith only [hl2,hdlog,hnlog]
  have hRlog : Real.log R≤48*M+10*M*Real.log (M+1) := by
    have hh := slope_log_upper D (rows s D)
    change Real.log R≤M*(Real.log (factor D : ℝ)+2*Real.log (M+1)) at hh
    have hf := mul_le_mul_of_nonneg_left hfac hm0.le
    nlinarith only [hh,hf]
  have hlogM : Real.log M≤Real.log (M+2) := Real.log_le_log hm0 (by linarith)
  have hlogM1 : Real.log (M+1)≤Real.log (M+2) := Real.log_le_log (by positivity) (by linarith)
  have hlog2 : 1≤Real.log (M+2) := by
    have hlarge : Real.exp 1≤M+2 := by linarith only [Real.exp_one_lt_three,hm]
    have hh := Real.log_le_log (Real.exp_pos 1) hlarge
    rwa [Real.log_exp] at hh
  have hUlog : Real.log (65536*M^2*R*(M+1)^2)≤1000*M*Real.log (M+2) := by
    have hlog65536 : Real.log (65536 : ℝ)=16*Real.log 2 := by
      rw [show (65536 : ℝ)=2^16 by norm_num,Real.log_pow]; norm_num
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hr0.ne',
      Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow,hlog65536]
    norm_num only [Nat.cast_ofNat]
    have hml := mul_le_mul_of_nonneg_left hlog2 hm0.le
    have hlm := mul_le_mul_of_nonneg_right hm (show 0≤Real.log (M+2) by linarith only [hlog2])
    have hm1 := mul_le_mul_of_nonneg_left hlogM1 hm0.le
    nlinarith only [hl2,hRlog,hlogM,hlogM1,hlog2,hml,hlm,hm1,hm]
  have hbound : -Real.log (accuracy s D)≤Real.exp (1000*M*Real.log (M+2)) :=
    hcost.trans (Real.le_exp_of_log_le hUlog)
  have hh := Real.exp_le_exp.mpr (show -Real.exp (1000*M*Real.log (M+2))≤
    Real.log (accuracy s D) by linarith only [hbound])
  rwa [Real.exp_log (accuracy_pos s D hD)] at hh

end FactorialRate

theorem localized_double_exponential_entropy_gap (s d : ℕ) (E : Set Plane)
    (hE : IsCompact E) (he : E.Nonempty) (hf : HasFormat s d E) :
    Real.exp (-Real.exp (1000*(FactorialRate.rows s (max 1 d) : ℝ)*
      Real.log ((FactorialRate.rows s (max 1 d) : ℝ)+2)))≤
      hausdorffDist E GMMCone.projection :=
  (FactorialRate.double_exponential_floor s (max 1 d) (le_max_left _ _)).trans
    (localized_atom_format_entropy_gap s d E hE he hf)

/-- A direct necessary format budget; coefficients and Boolean formulas
are unrestricted, and the target is the actual normalized entropy projection. -/
theorem localized_complexity_lower (s d : ℕ) (E : Set Plane)
    (hE : IsCompact E) (he : E.Nonempty) (hf : HasFormat s d E)
    (ε : ℝ) (hε : 0<ε) (hsmall : ε≤Real.exp (-1))
    (hclose : hausdorffDist E GMMCone.projection≤ε) :
    Real.log (Real.log ε⁻¹)≤1000*(FactorialRate.rows s (max 1 d) : ℝ)*
      Real.log ((FactorialRate.rows s (max 1 d) : ℝ)+2) := by
  have hlo := (localized_double_exponential_entropy_gap s d E hE he hf).trans hclose
  have hloglo := Real.log_le_log (Real.exp_pos _) hlo
  rw [Real.log_exp] at hloglo
  have hloghi := Real.log_le_log hε hsmall
  rw [Real.log_exp] at hloghi
  have hpos : 0<Real.log ε⁻¹ := by rw [Real.log_inv]; linarith only [hloghi]
  have hu : Real.log ε⁻¹≤Real.exp (1000*(FactorialRate.rows s (max 1 d) : ℝ)*
      Real.log ((FactorialRate.rows s (max 1 d) : ℝ)+2)) := by
    rw [Real.log_inv]; linarith only [hloglo]
  have hh := Real.log_le_log hpos hu
  rwa [Real.log_exp] at hh

end DiscreteEntropy.Approximation
