/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.EntropyAtomRate
import DiscreteEntropy.EntropyComplexityLaw

/-! Direct approximation complexity with separate polynomial count and degree.
For fixed degree, the necessary atom count is triple-logarithmic rather than
the square root of a triple logarithm. No matching upper is asserted. -/
noncomputable section
namespace DiscreteEntropy.Approximation
open Metric

namespace AtomRate

theorem log_accuracy_identity (s D : ℕ) (hD : 1 ≤ D) :
    -Real.log (accuracy s D) =
      4096*(D : ℝ)*(Separated.slope D (rows s D) : ℝ)^2*Real.log 2+
        Real.log (128*(Rate.lip D : ℝ)) := by
  have hl : (0 : ℝ) < Rate.lip D := by exact_mod_cast Rate.lip_pos D hD
  rw [accuracy,Real.log_div (margin_pos s D).ne' (by positivity),margin,
    Real.log_pow,beta,Real.log_inv,Real.log_pow]
  push_cast
  ring

theorem triple_exponential_floor (s D : ℕ) (hD : 1 ≤ D) :
    Real.exp (-Real.exp (Real.exp (100*(rows s D : ℝ)))) ≤ accuracy s D := by
  let M : ℝ := rows s D
  let N : ℝ := Separated.count D
  let R : ℝ := Separated.slope D (rows s D)
  have hn : 1 ≤ N := by dsimp only [N]; exact_mod_cast Separated.count_pos D
  have hnmNat : Separated.count D ≤ rows s D := by
    rw [rows,Nat.add_mul,one_mul]
    omega
  have hnm : N ≤ M := by dsimp only [N,M]; exact_mod_cast hnmNat
  have hm : 1 ≤ M := hn.trans hnm
  have hr : 1 ≤ R := by dsimp only [R]; exact_mod_cast Separated.slope_pos D (rows s D)
  have hd : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hdn : (D : ℝ) ≤ N := by
    dsimp only [N,Separated.count]
    push_cast
    nlinarith
  have hdm : (D : ℝ) ≤ M := hdn.trans hnm
  have hfac : Real.log (Separated.factor D : ℝ) ≤ 40*M := by
    have hh := (Separated.factor_log_bounds D).2.1
    change Real.log (Separated.factor D : ℝ) ≤ 36+2*(D : ℝ)+2*N at hh
    linarith
  have hpow : (1 : ℝ) ≤ 3^(rows s D) := one_le_pow₀ (by norm_num)
  have hRlog : Real.log R ≤ 40*M*3^(rows s D) := by
    have hh := Separated.log_slope_le D (rows s D)
    have hh' := mul_le_mul_of_nonneg_left hfac (by positivity : (0 : ℝ) ≤ 3^(rows s D))
    dsimp only [R]
    nlinarith only [hh,hh']
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hcost : -Real.log (accuracy s D) ≤ 8192*M*R^2 := by
    rw [log_accuracy_identity s D hD]
    have hh0 := Separated.log_denominator_le D hD
    change Real.log (128*(Rate.lip D : ℝ)) ≤ 10*N at hh0
    have hh : Real.log (128*(Rate.lip D : ℝ)) ≤ 10*M := by linarith only [hh0,hnm]
    change 4096*(D : ℝ)*R^2*Real.log 2+_ ≤ _
    have h1 := mul_le_mul_of_nonneg_left hl2 (by positivity : 0 ≤ 4096*(D : ℝ)*R^2)
    have h2 := mul_le_mul_of_nonneg_right hdm (sq_nonneg R)
    have h3 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ R^2 by nlinarith) (by linarith : 0 ≤ M)
    nlinarith only [hh,h1,h2,h3]
  have hUlog : Real.log (8192*M*R^2) ≤ 94*M*3^(rows s D) := by
    have hMlog := Real.log_le_sub_one_of_pos (by linarith : 0 < M)
    have hlog8192 : Real.log 8192 = 13*Real.log 2 := by
      convert Real.log_pow (2 : ℝ) 13 using 1 <;> norm_num
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by linarith),Real.log_pow,hlog8192]
    norm_num only [Nat.cast_ofNat]
    have hh := mul_le_mul_of_nonneg_left hpow (by linarith : 0 ≤ M)
    nlinarith only [hMlog,hRlog,hl2,hm,hh]
  have hVlog : Real.log (94*M*3^(rows s D)) ≤ 100*M := by
    have h94 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 94)
    have hMlog := Real.log_le_sub_one_of_pos (by linarith : 0 < M)
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by linarith),Real.log_pow]
    change Real.log 94+Real.log M+M*Real.log 3 ≤ _
    nlinarith only [h94,hMlog,h3,hm]
  have hT : -Real.log (accuracy s D) ≤ Real.exp (Real.exp (100*M)) :=
    hcost.trans ((Real.le_exp_of_log_le hUlog).trans
      (Real.exp_le_exp.mpr (Real.le_exp_of_log_le hVlog)))
  have hfinal := Real.exp_le_exp.mpr (show -Real.exp (Real.exp (100*M)) ≤
      Real.log (accuracy s D) by linarith only [hT])
  rwa [Real.exp_log (accuracy_pos s D hD)] at hfinal

end AtomRate

theorem atom_triple_exponential_entropy_gap (s d : ℕ) (E : Set Plane)
    (hE : IsCompact E) (he : E.Nonempty) (hf : HasFormat s d E) :
    Real.exp (-Real.exp (Real.exp (100*((s : ℝ)+1)*(((max 1 d : ℕ) : ℝ)+1)^2))) ≤
      hausdorffDist E GMMCone.projection := by
  have hh := (AtomRate.triple_exponential_floor s (max 1 d) (le_max_left _ _)).trans
    (atom_format_entropy_gap s d E hE he hf)
  simpa only [AtomRate.rows,Separated.count,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
    Nat.cast_one,mul_assoc] using hh

theorem atom_complexity_lower (s d : ℕ) (E : Set Plane)
    (hE : IsCompact E) (he : E.Nonempty) (hf : HasFormat s d E)
    (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ Real.exp (-Real.exp 1))
    (hclose : hausdorffDist E GMMCone.projection ≤ ε) :
    Real.log (Real.log (Real.log ε⁻¹)) ≤ 100*((s : ℝ)+1)*(((max 1 d : ℕ) : ℝ)+1)^2 := by
  have hlo := (atom_triple_exponential_entropy_gap s d E hE he hf).trans hclose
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
  have hu : Real.log ε⁻¹ ≤ Real.exp (Real.exp
      (100*((s : ℝ)+1)*(((max 1 d : ℕ) : ℝ)+1)^2)) := by
    rw [Real.log_inv]
    linarith only [hloglo]
  have hu2 := Real.log_le_log hpos hu
  rw [Real.log_exp] at hu2
  have hu3 := Real.log_le_log hpos2 hu2
  rwa [Real.log_exp] at hu3

theorem linear_atom_count_lower (s : ℕ) (E : Set Plane)
    (hE : IsCompact E) (he : E.Nonempty) (hf : HasFormat s 1 E)
    (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ Real.exp (-Real.exp 1))
    (hclose : hausdorffDist E GMMCone.projection ≤ ε) :
    Real.log (Real.log (Real.log ε⁻¹))/400-1 ≤ (s : ℝ) := by
  have hh := atom_complexity_lower s 1 E hE he hf ε hε hsmall hclose
  norm_num only [max_self,Nat.cast_one,one_add_one_eq_two,pow_two] at hh
  linarith only [hh]

end DiscreteEntropy.Approximation
