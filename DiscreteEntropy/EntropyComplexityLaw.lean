/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.EntropySeparatedRate

/-! Direct accuracy-versus-description bounds for the actual entropy projection.
The triple-exponential floor is a coarse consequence of the separated recurrence.
It is not a matching approximation rate. -/
noncomputable section
namespace DiscreteEntropy.Approximation
open Metric

namespace Separated

theorem log_slope_le (D j : ℕ) :
    Real.log (slope D j : ℝ) ≤ (3 : ℝ)^j*Real.log (factor D : ℝ) := by
  have hf : (1 : ℝ) ≤ factor D := by exact_mod_cast factor_pos D
  have hlog : 0 ≤ Real.log (factor D : ℝ) := Real.log_nonneg hf
  induction j with
  | zero => simpa only [slope,Nat.cast_one,Real.log_one,pow_zero,one_mul] using hlog
  | succ j ih =>
    have hs : (0 : ℝ) < slope D j := by exact_mod_cast slope_pos D j
    have hp : (1 : ℝ) ≤ 3^j := one_le_pow₀ (by norm_num)
    have hm := mul_le_mul_of_nonneg_right hp hlog
    rw [slope,Nat.cast_mul,Nat.cast_pow,
      Real.log_mul (by positivity) (by positivity),Real.log_pow,pow_succ]
    push_cast
    nlinarith only [ih,hm]

theorem log_accuracy_identity (D : ℕ) (hD : 1 ≤ D) :
    -Real.log (accuracy D) =
      4096*(D : ℝ)*(slope D (count D) : ℝ)^2*Real.log 2+
        Real.log (128*(Rate.lip D : ℝ)) := by
  have hl : (0 : ℝ) < Rate.lip D := by exact_mod_cast Rate.lip_pos D hD
  rw [accuracy,Real.log_div (margin_pos D).ne' (by positivity),margin,
    Real.log_pow,beta,Real.log_inv,Real.log_pow]
  push_cast
  ring

theorem log_denominator_le (D : ℕ) (hD : 1 ≤ D) :
    Real.log (128*(Rate.lip D : ℝ)) ≤ 10*(count D : ℝ) := by
  have hd : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hn : (1 : ℝ) ≤ count D := by exact_mod_cast count_pos D
  have hdn : (D : ℝ) ≤ count D := by
    simp only [count,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    nlinarith
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlN := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < count D)
  have hlD := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < D)
  have hid : (Rate.lip D : ℝ) = (count D : ℝ)*D*2^D := by
    simp only [Rate.lip,Rate.count,count,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hlog128 : Real.log 128 = 7*Real.log 2 := by
    convert Real.log_pow (2 : ℝ) 7 using 1 <;> norm_num
  rw [Real.log_mul (by norm_num) (by exact_mod_cast (Rate.lip_pos D hD).ne'),
    hid,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,hlog128]
  nlinarith only [hd,hn,hdn,hl2,hlN,hlD]

theorem triple_exponential_floor (D : ℕ) (hD : 1 ≤ D) :
    Real.exp (-Real.exp (Real.exp (100*((D : ℝ)+1)^2))) ≤ accuracy D := by
  let N : ℝ := count D
  let R : ℝ := slope D (count D)
  have hn : 1 ≤ N := by dsimp only [N]; exact_mod_cast count_pos D
  have hr : 1 ≤ R := by dsimp only [R]; exact_mod_cast slope_pos D (count D)
  have hd : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hdn : (D : ℝ) ≤ N := by
    dsimp only [N,count]
    push_cast
    nlinarith
  have hfac : Real.log (factor D : ℝ) ≤ 40*N := by
    have hh := (factor_log_bounds D).2.1
    change Real.log (factor D : ℝ) ≤ 36+2*(D : ℝ)+2*N at hh
    linarith
  have hpow : (1 : ℝ) ≤ 3^(count D) := one_le_pow₀ (by norm_num)
  have hRlog : Real.log R ≤ 40*N*3^(count D) := by
    have hh := log_slope_le D (count D)
    have hm := mul_le_mul_of_nonneg_left hfac (by positivity : (0 : ℝ) ≤ 3^(count D))
    dsimp only [R]
    nlinarith only [hh,hm]
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hcost : -Real.log (accuracy D) ≤ 8192*N*R^2 := by
    rw [log_accuracy_identity D hD]
    have hh := log_denominator_le D hD
    change Real.log (128*(Rate.lip D : ℝ)) ≤ 10*N at hh
    change 4096*(D : ℝ)*R^2*Real.log 2+_ ≤ _
    have h1 := mul_le_mul_of_nonneg_left hl2 (by positivity : 0 ≤ 4096*(D : ℝ)*R^2)
    have h2 := mul_le_mul_of_nonneg_right hdn (sq_nonneg R)
    have h3 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ R^2 by nlinarith) (by linarith : 0 ≤ N)
    nlinarith only [hh,h1,h2,h3]
  have hUlog : Real.log (8192*N*R^2) ≤ 94*N*3^(count D) := by
    have hNlog := Real.log_le_sub_one_of_pos (by linarith : 0 < N)
    have hlog8192 : Real.log 8192 = 13*Real.log 2 := by
      convert Real.log_pow (2 : ℝ) 13 using 1 <;> norm_num
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by linarith),Real.log_pow,hlog8192]
    norm_num only [Nat.cast_ofNat]
    have hm := mul_le_mul_of_nonneg_left hpow (by linarith : 0 ≤ N)
    nlinarith only [hNlog,hRlog,hl2,hn,hm]
  have hVlog : Real.log (94*N*3^(count D)) ≤ 100*N := by
    have h94 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 94)
    have hNlog := Real.log_le_sub_one_of_pos (by linarith : 0 < N)
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by linarith),Real.log_pow]
    change Real.log 94+Real.log N+N*Real.log 3 ≤ _
    nlinarith only [h94,hNlog,h3,hn]
  have hT : -Real.log (accuracy D) ≤ Real.exp (Real.exp (100*N)) :=
    hcost.trans ((Real.le_exp_of_log_le hUlog).trans
      (Real.exp_le_exp.mpr (Real.le_exp_of_log_le hVlog)))
  have hfinal := Real.exp_le_exp.mpr (show -Real.exp (Real.exp (100*N)) ≤
      Real.log (accuracy D) by linarith only [hT])
  rw [Real.exp_log (accuracy_pos D hD)] at hfinal
  simpa only [N,count,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using hfinal

end Separated

theorem triple_exponential_entropy_gap (s d : ℕ) (E : Set Plane)
    (hE : IsCompact E) (he : E.Nonempty) (hf : HasFormat s d E) :
    Real.exp (-Real.exp (Real.exp (100*(((max 1 (s*d) : ℕ) : ℝ)+1)^2))) ≤
      hausdorffDist E GMMCone.projection := by
  exact (Separated.triple_exponential_floor (max 1 (s*d)) (le_max_left _ _)).trans
    (separated_format_entropy_gap s d E hE he hf)

theorem entropy_complexity_log_lower (s d : ℕ) (E : Set Plane)
    (hE : IsCompact E) (he : E.Nonempty) (hf : HasFormat s d E)
    (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ Real.exp (-Real.exp 1))
    (hclose : hausdorffDist E GMMCone.projection ≤ ε) :
    Real.log (Real.log (Real.log ε⁻¹)) ≤ 100*(((max 1 (s*d) : ℕ) : ℝ)+1)^2 := by
  have hlo := (triple_exponential_entropy_gap s d E hE he hf).trans hclose
  have hloglo := Real.log_le_log (Real.exp_pos _) hlo
  rw [Real.log_exp] at hloglo
  have hloghi := Real.log_le_log hε hsmall
  rw [Real.log_exp] at hloghi
  have hbase : Real.exp 1 ≤ Real.log ε⁻¹ := by
    rw [Real.log_inv]
    linarith only [hloghi]
  have hpos : 0 < Real.log ε⁻¹ := (Real.exp_pos 1).trans_le hbase
  have hpos2 : 0 < Real.log (Real.log ε⁻¹) := Real.log_pos
    ((Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le hbase)
  have hu : Real.log ε⁻¹ ≤ Real.exp (Real.exp (100*(((max 1 (s*d) : ℕ) : ℝ)+1)^2)) := by
    rw [Real.log_inv]
    linarith only [hloglo]
  have hu2 := Real.log_le_log hpos hu
  rw [Real.log_exp] at hu2
  have hu3 := Real.log_le_log hpos2 hu2
  rwa [Real.log_exp] at hu3

theorem entropy_complexity_lower (s d : ℕ) (E : Set Plane)
    (hE : IsCompact E) (he : E.Nonempty) (hf : HasFormat s d E)
    (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ Real.exp (-Real.exp 1))
    (hclose : hausdorffDist E GMMCone.projection ≤ ε) :
    Real.sqrt (Real.log (Real.log (Real.log ε⁻¹)))/10 ≤
      ((max 1 (s*d) : ℕ) : ℝ)+1 := by
  have hh := entropy_complexity_log_lower s d E hE he hf ε hε hsmall hclose
  have hs : Real.sqrt (Real.log (Real.log (Real.log ε⁻¹))) ≤
      10*(((max 1 (s*d) : ℕ) : ℝ)+1) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith only [hh]⟩
  linarith only [hs]

end DiscreteEntropy.Approximation
