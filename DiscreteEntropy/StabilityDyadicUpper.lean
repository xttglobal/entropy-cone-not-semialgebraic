/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.StabilityModulus

/-! The exact dyadic replica upper, and its optimized logarithmic consequence.
These are universal upper bounds, not a matching sharp stability law. -/
noncomputable section
open scoped Classical
namespace DiscreteEntropy.Stability
open GMMCone Set

theorem total_error_le {h : Fin 15 → ℝ} (ε : ℝ)
    (he : ∀ i, errorAt i h ≤ ε*principal h) :
    error h ≤ 4*ε*principal h := by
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

theorem dyadic_coefficient_nonneg (n : ℕ) :
    0 ≤ ((n : ℝ)-1)*(2 : ℝ)^n+1 := by
  cases n with
  | zero => norm_num
  | succ n =>
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hp : 0 ≤ (2 : ℝ)^(n+1) := (pow_pos (by norm_num) _).le
    push_cast
    nlinarith only [mul_nonneg hn hp]

/-- No error tolerance or normalization premise is required. -/
theorem dyadic_deficit_upper {h : Fin 15 → ℝ} (hh : h ∈ AlmostEntropicCone)
    (n : ℕ) :
    (2*(2 : ℝ)^n-1)*deficit h ≤
      principal h+(((n : ℝ)-1)*(2 : ℝ)^n+1)*error h := by
  have ha : decode15 h ∈ Indexed.AlmostEntropic (Fin 4) := by
    simpa only [Indexed.almostEntropic_fin4_eq] using (decode15_mem_iff h).mpr hh
  have hi := Indexed.SumIngleton.family ha n {0} {1} {2} {3} {2} {3}
  rw [indexed_ing,indexed_error,indexed_cmi,cmi_empty] at hi
  change 0 ≤ ((2 : ℝ)^n-1)*(-deficit h)+(2 : ℝ)^n*(-deficit h)+
    principal h+(((n : ℝ)-1)*(2 : ℝ)^n+1)*error h at hi
  linarith only [hi]

/-- An exact upper at every natural replica depth. -/
theorem uniform_error_dyadic_upper {h : Fin 15 → ℝ} (hh : h ∈ AlmostEntropicCone)
    (ε : ℝ) (hM : 0 < principal h)
    (he : ∀ i, errorAt i h ≤ ε*principal h) (n : ℕ) :
    deficit h/principal h ≤
      (1+4*ε*(((n : ℝ)-1)*(2 : ℝ)^n+1))/(2*(2 : ℝ)^n-1) := by
  have hp1 : (1 : ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have hden : 0 < 2*(2 : ℝ)^n-1 := by linarith only [hp1]
  have hi := dyadic_deficit_upper hh n
  have hj := mul_le_mul_of_nonneg_left (total_error_le ε he) (dyadic_coefficient_nonneg n)
  apply (div_le_iff₀ hM).mpr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hden).mpr
  nlinarith only [hi,hj]

/-- All alphabets and all real weights; no uniformity or independence assumption.
The leading logarithmic coefficient is 2/log 2. -/
theorem uniform_error_logarithmic_upper {h : Fin 15 → ℝ} (hh : h ∈ AlmostEntropicCone)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : 0 < principal h)
    (he : ∀ i, errorAt i h ≤ ε*principal h) :
    deficit h/principal h ≤ (2/Real.log 2)*ε*Real.log ε⁻¹+ε+2*ε^2 := by
  let L := Real.log ε⁻¹
  have hL0 : 0 ≤ L := Real.log_nonneg ((one_le_inv₀ hε).mpr hε1)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let t := L/Real.log 2
  let n := Nat.ceil t
  have ht : 0 ≤ t := div_nonneg hL0 hl.le
  have hnt : t ≤ (n : ℝ) := Nat.le_ceil t
  have htn : (n : ℝ) ≤ t+1 := (Nat.ceil_lt_add_one ht).le
  have hp : (0 : ℝ) < 2^n := pow_pos (by norm_num) n
  have hpower : ε⁻¹ ≤ (2 : ℝ)^n := by
    apply (Real.log_le_log_iff (inv_pos.mpr hε) hp).mp
    rw [Real.log_pow]
    exact (div_le_iff₀ hl).mp hnt
  have hepower : (1 : ℝ) ≤ ε*(2 : ℝ)^n := by
    have hi := mul_le_mul_of_nonneg_left hpower hε.le
    simpa only [mul_inv_cancel₀ hε.ne'] using hi
  have ha : decode15 h ∈ Indexed.AlmostEntropic (Fin 4) := by
    simpa only [Indexed.almostEntropic_fin4_eq] using (decode15_mem_iff h).mpr hh
  have hi := Indexed.SumIngleton.family_equal_coeff ha n {0} {1} {2} {3} {2} {3}
  rw [indexed_ing,indexed_error,indexed_cmi,cmi_empty] at hi
  change 0 ≤ (2 : ℝ)^n*(-deficit h+-deficit h)+2*principal h+
    (((n : ℝ)-1)*(2 : ℝ)^n+1)*error h at hi
  have hj := mul_le_mul_of_nonneg_left (total_error_le ε he) (dyadic_coefficient_nonneg n)
  have hc : ((n : ℝ)-1)*(2 : ℝ)^n+1 ≤ t*(2 : ℝ)^n+1 := by
    nlinarith only [mul_le_mul_of_nonneg_right htn hp.le]
  have hcs := mul_le_mul_of_nonneg_right hc (show 0 ≤ 4*ε*principal h by positivity)
  have hm := mul_le_mul_of_nonneg_right hepower hM.le
  have hm2 := mul_le_mul_of_nonneg_right hepower (show 0 ≤ 4*ε*principal h by positivity)
  have hid : (2/Real.log 2)*ε*Real.log ε⁻¹+ε+2*ε^2 =
      2*ε*t+ε+2*ε^2 := by dsimp [t,L]; ring
  rw [hid]
  apply (div_le_iff₀ hM).mpr
  apply (mul_le_mul_iff_of_pos_left hp).mp
  nlinarith only [hi,hj,hcs,hm,hm2]

theorem uniform_error_three_upper {h : Fin 15 → ℝ} (hh : h ∈ AlmostEntropicCone)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : 0 < principal h)
    (he : ∀ i, errorAt i h ≤ ε*principal h) :
    deficit h/principal h ≤ 3*ε*(1+Real.log ε⁻¹) := by
  have hu := uniform_error_logarithmic_upper hh ε hε hε1 hM he
  have hL : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε).mpr hε1)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 2/Real.log 2 ≤ (3 : ℝ) := by
    apply (div_le_iff₀ hl).mpr
    linarith only [Real.log_two_gt_d9]
  have hs := mul_le_mul_of_nonneg_right hc (mul_nonneg hε.le hL)
  have he2 := mul_le_mul_of_nonneg_left hε1 hε.le
  nlinarith only [hu,hs,he2]

/-- The literal finite-law modulus, with the every-scale lower bound of `modulus_bracket`. -/
theorem modulus_improved_bracket (ε : ℝ) (hε : 0 < ε)
    (hsmall : ε ≤ Real.exp (-6000)) :
    ε*Real.sqrt (Real.log ε⁻¹)/36 ≤ modulus ε ∧
      modulus ε ≤ (2/Real.log 2)*ε*Real.log ε⁻¹+ε+2*ε^2 := by
  have hε1 : ε ≤ 1 := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  refine ⟨(modulus_bracket ε hε hsmall).1,?_⟩
  have hnonempty : (ratios ε).Nonempty := by
    obtain ⟨α,p,hM,he,_⟩ := every_small_error_lower ε hε hsmall
    obtain ⟨q,hq⟩ := entropyProfile_mem_entropic p
    refine ⟨_,q,?_,?_,rfl⟩
    · rwa [hq]
    · intro i
      rw [hq]
      exact (he i).le
  apply csSup_le hnonempty
  rintro r ⟨p,hM,he,rfl⟩
  exact uniform_error_logarithmic_upper
    (subset_closure ⟨_,entropyProfile_mem_entropic p,rfl⟩) ε hε hε1 hM he

end DiscreteEntropy.Stability
