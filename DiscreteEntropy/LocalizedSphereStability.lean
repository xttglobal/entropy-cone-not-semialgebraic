/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.LocalizedSphereResources
import DiscreteEntropy.StabilityDyadicUpper

/-! The localized sphere gives an actual every-error log/loglog lower.
The remaining iterated-logarithmic gap to the upper is not closed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical
namespace DiscreteEntropy.LocalizedSphere
open Foundations.Entropy Foundations.Entropy.FiniteLaw GMMCone Stability Set

theorem scale_choice (L : ℝ) (hL : 8192≤L) :
    ∃ d : ℕ, 32≤d ∧ L/(24*Real.log L)≤(d : ℝ) ∧
      3*(d : ℝ)*Real.log (d : ℝ)≤L/4 := by
  have hL0 : 0<L := by linarith only [hL]
  have hlower := Real.log_le_log (by norm_num : (0 : ℝ)<8192) hL
  have h8192 : Real.log (8192 : ℝ)=13*Real.log 2 := by
    rw [show (8192 : ℝ)=2^13 by norm_num,Real.log_pow]
    norm_num
  rw [h8192] at hlower
  have hl : 1≤Real.log L := by linarith only [hlower,Real.log_two_gt_d9]
  have hl0 : 0<Real.log L := by linarith only [hl]
  have h2 : Real.log 2≤1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)
    linarith only [hh]
  have hh := Real.log_le_sub_one_of_pos (show 0<L/8192 by positivity)
  rw [Real.log_div hL0.ne' (by norm_num),h8192] at hh
  have hlog : Real.log L≤L/512 := by linarith only [hh,h2,hL]
  let t := L/(12*Real.log L)
  let d := ⌊t⌋₊
  have ht0 : 0≤t := by dsimp [t]; positivity
  have ht42 : 42≤t := by
    apply (le_div_iff₀ (show 0<12*Real.log L by positivity)).mpr
    nlinarith only [hlog,hl]
  have hdle : (d : ℝ)≤t := Nat.floor_le ht0
  have hdlt : t<(d : ℝ)+1 := Nat.lt_floor_add_one t
  have hd32 : 32≤d := by
    have hh : (32 : ℝ)≤d := by linarith only [ht42,hdlt]
    exact_mod_cast hh
  have hdR : (0 : ℝ)≤d := Nat.cast_nonneg d
  have htL : t≤L := by
    apply (div_le_iff₀ (show 0<12*Real.log L by positivity)).mpr
    nlinarith only [hL0,mul_nonneg hL0.le (show 0≤Real.log L-1 by linarith only [hl])]
  have hdL : (d : ℝ)≤L := hdle.trans htL
  have hdpos : (0 : ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hlogd := Real.log_le_log hdpos hdL
  have hlogprod := mul_le_mul_of_nonneg_left hlogd hdR
  have hnt : (d : ℝ)*(12*Real.log L)≤L :=
    (le_div_iff₀ (show 0<12*Real.log L by positivity)).mp hdle
  refine ⟨d,hd32,?_,by nlinarith only [hlogprod,hnt]⟩
  have he : L/(24*Real.log L)=t/2 := by dsimp [t]; ring
  rw [he]
  linarith only [ht42,hdlt]

/-- Every sufficiently small error has a literal finite witness, with no
unproved extremal-graph or probability-selection premise. -/
theorem every_small_error_lower (ε : ℝ) (hε : 0<ε)
    (hsmall : ε≤Real.exp (-8192)) :
    ∃ (α : Fin 4 → Type) (p : FiniteLaw ((i : Fin 4) → α i)),
      let h := encode15 (entropyProfile p)
      0<principal h ∧ (∀ i, errorAt i h≤ε*principal h) ∧
      ε*Real.log ε⁻¹/(240*Real.log (Real.log ε⁻¹))≤deficit h/principal h := by
  let L := Real.log ε⁻¹
  have hL : 8192≤L := by
    have hh := Real.log_le_log hε hsmall
    rw [Real.log_exp] at hh
    dsimp [L]
    rw [Real.log_inv]
    linarith only [hh]
  obtain ⟨d,hd,hroot,hscale⟩ := scale_choice L hL
  obtain ⟨α,p,he,hD,hM⟩ := exists_resources d hd
  let h := encode15 (entropyProfile p)
  let t := 10*Real.log (d : ℝ)
  have hl := log_dimension d hd
  have ht : 1≤t := by dsimp [t]; linarith only [hl]
  have ht0 : 0<t := by linarith only [ht]
  have hdR : (0 : ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hpow : (d : ℝ)^(3*d)≤Real.exp (L/4) := by
    apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
    rw [Real.log_pow,Real.log_exp]
    push_cast
    exact hscale
  have hexp : Real.exp (L/4)≤ε⁻¹ := by
    calc
      _≤Real.exp L := Real.exp_le_exp.mpr (by linarith only [hL])
      _=ε⁻¹ := Real.exp_log (inv_pos.mpr hε)
  have hpad : principal h≤t/ε := by
    calc
      principal h≤(d : ℝ)^(3*d) := hM
      _≤Real.exp (L/4) := hpow
      _≤ε⁻¹ := hexp
      _≤t/ε := by
        rw [div_eq_mul_inv]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right ht (inv_pos.mpr hε).le
  obtain ⟨β,q,hqe,hqD,hqM⟩ := exists_principal_adjustment p (t/ε) hpad
  have hMpos : 0<principal (encode15 (entropyProfile q)) := by rw [hqM]; positivity
  refine ⟨β,q,hMpos,?_,?_⟩
  · intro i
    rw [hqe i,hqM]
    have hid : ε*(t/ε)=t := by field_simp
    rw [hid]
    exact he i
  · have hdlo : ε*(d : ℝ)/10≤deficit (encode15 (entropyProfile q))/
        principal (encode15 (entropyProfile q)) := by
      apply (le_div_iff₀ hMpos).mpr
      rw [hqM,hqD]
      calc
        ε*(d : ℝ)/10*(t/ε)=(d : ℝ)*Real.log (d : ℝ) := by
          dsimp [t]
          field_simp
        _≤deficit h := hD
    have hh := mul_le_mul_of_nonneg_left hroot (show 0≤ε/10 by positivity)
    have heq : ε*L/(240*Real.log L)=ε/10*(L/(24*Real.log L)) := by ring
    change ε*L/(240*Real.log L)≤_
    rw [heq]
    have hid : ε/10*(d : ℝ)=ε*(d : ℝ)/10 := by ring
    rw [hid] at hh
    exact hh.trans hdlo

theorem modulus_lower (ε : ℝ) (hε : 0<ε) (hsmall : ε≤Real.exp (-8192)) :
    ε*Real.log ε⁻¹/(240*Real.log (Real.log ε⁻¹)) ≤ modulus ε := by
  have hε1 : ε≤1 := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hbdd : BddAbove (ratios ε) :=
    ⟨10*ε*Real.log ((Real.exp 1+1)/ε),ratios_upper ε hε hε1⟩
  obtain ⟨α,p,hM,he,hlo⟩ := every_small_error_lower ε hε hsmall
  obtain ⟨q,hq⟩ := entropyProfile_mem_entropic p
  have hmem : deficit (encode15 (entropyProfile p))/principal (encode15 (entropyProfile p))∈ratios ε := by
    refine ⟨q,?_,?_,?_⟩
    · rwa [hq]
    · intro i
      rw [hq]
      exact he i
    · rw [hq]
  exact hlo.trans (le_csSup hbdd hmem)

theorem modulus_bracket (ε : ℝ) (hε : 0<ε) (hsmall : ε≤Real.exp (-8192)) :
    ε*Real.log ε⁻¹/(240*Real.log (Real.log ε⁻¹)) ≤ modulus ε ∧
      modulus ε≤(2/Real.log 2)*ε*Real.log ε⁻¹+ε+2*ε^2 := by
  refine ⟨modulus_lower ε hε hsmall,?_⟩
  exact (modulus_improved_bracket ε hε
    (hsmall.trans (Real.exp_le_exp.mpr (by norm_num)))).2

end DiscreteEntropy.LocalizedSphere
