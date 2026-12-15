/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.LocalizedSphereEntropy

/-! An unconditional finite-law family with ratio linear in d and
principal information at most d^(3d). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical
namespace DiscreteEntropy.LocalizedSphere
open Foundations.Entropy Foundations.Entropy.FiniteLaw RSPalette RSUniform GMMCone

theorem log_dimension (d : ℕ) (hd : 32≤d) : 1≤Real.log (d : ℝ) := by
  have hh := Real.log_le_log (by norm_num : (0 : ℝ)<4)
    (show (4 : ℝ)≤d by exact_mod_cast (show 4≤d by omega))
  rw [show (4 : ℝ)=2^2 by norm_num,Real.log_pow] at hh
  norm_num at hh
  linarith only [hh,Real.log_two_gt_d9]

theorem endpoint_box_bound (d : ℕ) (hd : 0<d) :
    (d : ℝ)*Real.log ((d^4+d^3 : ℕ) : ℝ) ≤
      4*(d : ℝ)*Real.log (d : ℝ)+1 := by
  have hdR : (0 : ℝ)<d := by exact_mod_cast hd
  have hi := Real.log_le_sub_one_of_pos (show (0 : ℝ)<1+(d : ℝ)⁻¹ by positivity)
  have he : ((d^4+d^3 : ℕ) : ℝ)=(d : ℝ)^4*(1+(d : ℝ)⁻¹) := by
    push_cast
    field_simp
  rw [he,Real.log_mul (by positivity) (by positivity),Real.log_pow]
  have hh := mul_le_mul_of_nonneg_left hi hdR.le
  have hc : (d : ℝ)*(d : ℝ)⁻¹=1 := mul_inv_cancel₀ hdR.ne'
  nlinarith only [hh,hc]

theorem sphere_log_bound (d : ℕ) (hd : 0<d) (R : Finset (Fin d → ℕ))
    (hk : 0<R.card)
    (hsize : ((d^4 : ℕ) : ℝ)^d ≤
      (R.card : ℝ)*((d : ℝ)*((d^4 : ℕ) : ℝ)^2)) :
    (4*(d : ℝ)-9)*Real.log (d : ℝ) ≤ Real.log (R.card : ℝ) := by
  have hdR : (0 : ℝ)<d := by exact_mod_cast hd
  have hkR : (0 : ℝ)<R.card := by exact_mod_cast hk
  have hh := Real.log_le_log (by positivity : (0 : ℝ)<((d^4 : ℕ) : ℝ)^d) hsize
  rw [Real.log_pow,Real.log_mul hkR.ne' (by positivity),
    Real.log_mul hdR.ne' (by positivity),Real.log_pow] at hh
  simp only [Nat.cast_pow,Real.log_pow] at hh
  norm_num at hh
  nlinarith only [hh]

/-- There is one actual finite witness at every integer dimension >=32.
No unproved graph family or asymptotic premise occurs. -/
theorem exists_resources (d : ℕ) (hd : 32≤d) :
    ∃ (α : Fin 4 → Type) (p : FiniteLaw ((i : Fin 4) → α i)),
      let h := encode15 (entropyProfile p)
      (∀ i, Stability.errorAt i h ≤ 10*Real.log (d : ℝ)) ∧
      (d : ℝ)*Real.log (d : ℝ) ≤ deficit h ∧
      principal h ≤ (d : ℝ)^(3*d) := by
  have hd0 : 0<d := by omega
  have hdR : (0 : ℝ)<d := by exact_mod_cast hd0
  have hl := log_dimension d hd
  have he := endpoint_box_bound d hd0
  obtain ⟨R,hR,hf,hk,hsize⟩ := exists_sphere (d := d) (m := d^4) hd0 (by positivity)
  letI : NeZero (d^3) := ⟨by positivity⟩
  letI : Nonempty {r // r ∈ R} := by
    obtain ⟨r,hr⟩ := Finset.card_pos.mp hk
    exact ⟨⟨r,hr⟩⟩
  have hr := sphere_log_bound d hd0 R hk hsize
  let I := incidence (b := d^3) R hR hf
  let p := RSPalette.law I (flat (Edge R (d^3)))
  refine ⟨RSPalette.Alphabet (Endpoint d (d^4) (d^3))
    (Endpoint d (d^4) (d^3)) (Color d (d^3)),p,?_,?_,?_⟩
  · intro i
    have hi := error_upper (b := d^3) R hR hf i
    change Stability.errorAt i (encode15 (entropyProfile p)) ≤ _ at hi
    nlinarith only [hi,he,hr,hl]
  · have hi := deficit_lower (b := d^3) R hR hf
    change _ ≤ deficit (encode15 (entropyProfile p)) at hi
    simp only [Nat.cast_pow,Real.log_pow] at hi
    norm_num only [Nat.cast_ofNat] at hi
    have hd32 : (32 : ℝ)≤d := by exact_mod_cast hd
    have hh := mul_nonneg (show 0≤(d : ℝ)-32 by linarith only [hd32]) (show 0≤Real.log (d : ℝ) by linarith only [hl])
    nlinarith only [hi,he,hr,hl,hh]
  · have hp := (scores (b := d^3) R hR hf).2.2
    change principal (encode15 (entropyProfile p)) = _ at hp
    rw [hp]
    simp only [Nat.cast_pow,Real.log_pow,← pow_mul]
    have h2 : Real.log 2≤1 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)
      linarith only [hh]
    have hh := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ)≤(d : ℝ)^(3*d) by positivity)
    have hn := mul_nonneg hdR.le (show 0≤Real.log (d : ℝ) by linarith only [hl])
    nlinarith only [hh,hn]

end DiscreteEntropy.LocalizedSphere
