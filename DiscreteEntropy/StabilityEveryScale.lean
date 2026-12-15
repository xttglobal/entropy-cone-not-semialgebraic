/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.FiniteCommonPadding
import DiscreteEntropy.RSQuantitativeWitness

/-! An actual finite-law stability lower at every sufficiently small error.
This gives an epsilon times square-root-log lower, not a matching sharp law. -/
noncomputable section
set_option maxHeartbeats 2000000
open scoped Classical
open Foundations.Entropy Foundations.Entropy.FiniteLaw
namespace DiscreteEntropy.Stability
open RSCyclic RSUniform GMMCone

theorem cyclic_errorAt {G : Type} [AddCommGroup G] [Fintype G]
    (R : Finset G) [Nonempty {r // r ∈ R}] (hf : ThreeAPFree (R : Set G))
    (hd : Function.Injective (fun a : G => a+a)) (i : Fin 4) :
    errorAt i (encode15 (entropyProfile (RSPalette.law (incidence R hf) (flat (Edge R))))) =
      Real.log (Fintype.card G : ℝ)-Real.log (R.card : ℝ) := by
  let p := RSPalette.law (incidence R hf) (flat (Edge R))
  have he := RSPalette.profile_eq_expected (incidence R hf) (flat (Edge R))
  generalize entropyProfile (RSPalette.law (incidence R hf) (flat (Edge R))) {2}=a at he
  generalize entropyProfile (RSPalette.law (incidence R hf) (flat (Edge R))) {3}=b at he
  have hzero := entropyProfile_empty p
  have hx : entropy (map (incidence R hf).x (flat (Edge R))) = Real.log (Fintype.card G : ℝ) := by
    change entropy (map (x R) (flat (Edge R))) = _
    rw [map_x,flat_entropy]
  have hy : entropy (map (incidence R hf).y (flat (Edge R))) = Real.log (Fintype.card G : ℝ) := by
    change entropy (map (y R) (flat (Edge R))) = _
    rw [map_y,flat_entropy]
  have hz : entropy (map (incidence R hf).z (flat (Edge R))) = Real.log (Fintype.card G : ℝ) := by
    change entropy (map (z R) (flat (Edge R))) = _
    rw [map_z R hd,flat_entropy]
  fin_cases i <;>
    change conditionalMutualInformation _ _ _ (encode15 (entropyProfile p)) = _
  all_goals
    simp only [conditionalMutualInformation,_root_.add_apply,_root_.sub_apply,
      entropyCoordinate_apply,decode15_encode15 hzero] <;>
    dsimp only [p] <;>
    simp only [he] <;> simp +decide [RSPalette.expected,hx,hy,hz,edge_entropy] <;> ring

theorem exists_precise_resources (d : ℕ) (hd : 0 < d) :
    ∃ (n k : ℕ) (α : Fin 4 → Type) (p : FiniteLaw ((i : Fin 4) → α i)),
      0 < k ∧ 2*k < n ∧ 2^(d*d) ≤ n ∧ n ≤ k*2^(6*d) ∧
      n ≤ 3*2^(d*(d+1)) ∧
      (∀ i, errorAt i (encode15 (entropyProfile p)) = Real.log (n : ℝ)-Real.log (k : ℝ)) ∧
      deficit (encode15 (entropyProfile p)) = 3*Real.log (k : ℝ)-2*Real.log (n : ℝ) ∧
      principal (encode15 (entropyProfile p)) = (n : ℝ)*Real.log 2-Real.log (n : ℝ) := by
  obtain ⟨M,T,hT,hfree,hpos,hl,hu,hn,hsize⟩ := RSBehrend.exists_bounded_family d hd
  letI : NeZero (2*M+1) := ⟨by omega⟩
  let G := ZMod (2*M+1)
  let R : Finset G := T.image (fun a : ℕ => (a : ZMod (2*M+1)))
  have hcard : R.card = T.card := Finset.card_image_of_injOn
    ((RSBehrend.natCast_injOn_range M).mono hT)
  have hr : R.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact hpos)
  letI : Nonempty {r // r ∈ R} := by obtain ⟨r,hr⟩ := hr; exact ⟨⟨r,hr⟩⟩
  have hf : ThreeAPFree (R : Set G) := RSBehrend.natCast_threeAPFree M T hT hfree
  let p := RSPalette.law (incidence R hf) (flat (Edge R))
  have hcG : Fintype.card G = 2*M+1 := ZMod.card _
  refine ⟨2*M+1,T.card,RSPalette.Alphabet G G G,p,hpos,by omega,hl,hu,hn,?_,?_,?_⟩
  · intro i
    simpa only [hcard,hcG] using cyclic_errorAt R hf (double_injective M) i
  · simpa only [hcard,hcG] using (RSUniversalStabilityLower.cyclic_functionals R hf (double_injective M)).1
  · simpa only [hcard,hcG] using (RSQuantitative.cyclic_resources R hf (double_injective M)).2

theorem scale_choice (L : ℝ) (hL : 6000 ≤ L) :
    ∃ d : ℕ, 36 ≤ d ∧ Real.sqrt L ≤ 3*(d : ℝ) ∧
      2+(d : ℝ)*((d : ℝ)+1)*Real.log 2 ≤ L/2 := by
  have hL0 : 0 ≤ L := by linarith only [hL]
  have hs := Real.sq_sqrt hL0
  have hs0 := Real.sqrt_nonneg L
  have hs72 : 72 ≤ Real.sqrt L := by nlinarith only [hL,hs,hs0]
  let d := ⌊Real.sqrt L/2⌋₊
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdle : (d : ℝ) ≤ Real.sqrt L/2 := Nat.floor_le (by positivity)
  have hdlt : Real.sqrt L/2 < (d : ℝ)+1 := Nat.lt_floor_add_one _
  have hd36 : 36 ≤ d := by
    have h : (35 : ℝ) < d := by linarith only [hdlt,hs72]
    exact_mod_cast h
  refine ⟨d,hd36,by linarith only [hdlt,hs72],?_⟩
  have hdSq := mul_self_le_mul_self hd0 hdle
  have h2 : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [hh]
  have hm := mul_le_mul_of_nonneg_left h2 (mul_nonneg hd0 (by positivity : 0 ≤ (d : ℝ)+1))
  have hh := mul_nonneg hs0 (show 0 ≤ Real.sqrt L-4 by linarith only [hs72])
  nlinarith only [hL,hs,hdle,hdSq,hm,hh]

/-- For every small error, one actual finite law has all four errors exactly
epsilon times its principal information, and a square-root-logarithmic deficit. -/
theorem every_small_error_lower (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ Real.exp (-6000)) :
    ∃ (α : Fin 4 → Type) (p : FiniteLaw ((i : Fin 4) → α i)),
      let h := encode15 (entropyProfile p)
      0 < principal h ∧ (∀ i, errorAt i h = ε*principal h) ∧
        ε*Real.sqrt (Real.log ε⁻¹)/36 ≤ deficit h/principal h := by
  let L := Real.log ε⁻¹
  have hL : 6000 ≤ L := by
    have hh := Real.log_le_log hε hsmall
    rw [Real.log_exp] at hh
    dsimp [L]
    rw [Real.log_inv]
    linarith only [hh]
  obtain ⟨d,hd,hroot,hscale⟩ := scale_choice L hL
  obtain ⟨n,k,α,p,hk,hnk,hl,hu,hn,he,hD,hM⟩ := exists_precise_resources d (by omega)
  let h := encode15 (entropyProfile p)
  let t := Real.log (n : ℝ)-Real.log (k : ℝ)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hdR : (36 : ℝ) ≤ d := by exact_mod_cast hd
  have ht : 1/2 < t := by
    have hnkR : 2*(k : ℝ) < n := by exact_mod_cast hnk
    have hh := Real.log_lt_log (by positivity : (0 : ℝ) < 2*(k : ℝ)) hnkR
    rw [Real.log_mul (by norm_num) hkR.ne'] at hh
    have h2 : (1/2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    dsimp [t]
    linarith only [hh,h2]
  have ht0 : 0 < t := by linarith only [ht]
  have hloglower : (d : ℝ)^2*Real.log 2 ≤ Real.log (n : ℝ) := by
    have hpow : (2 : ℝ)^(d*d) ≤ n := by exact_mod_cast hl
    have hh := Real.log_le_log (by positivity : (0 : ℝ) < 2^(d*d)) hpow
    rw [Real.log_pow] at hh
    convert hh using 1 <;> push_cast <;> ring
  have htupper : t ≤ 6*(d : ℝ)*Real.log 2 := by
    have hpow : (n : ℝ) ≤ (k : ℝ)*2^(6*d) := by exact_mod_cast hu
    have hh := Real.log_le_log hnR hpow
    rw [Real.log_mul hkR.ne' (by positivity),Real.log_pow] at hh
    push_cast at hh
    dsimp [t]
    linarith only [hh]
  have hratio : (d : ℝ)*t ≤ 12*deficit h := by
    have hh := mul_le_mul_of_nonneg_left htupper (show 0 ≤ (d : ℝ)+36 by positivity)
    have hp := mul_nonneg (mul_nonneg (Nat.cast_nonneg d)
      (show 0 ≤ (d : ℝ)-36 by linarith only [hdR]))
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    change deficit h = _ at hD
    rw [hD]
    dsimp [t] at *
    nlinarith only [hh,hp,hloglower]
  have hlogupper : Real.log (n : ℝ) ≤ L/2 := by
    have hpow : (n : ℝ) ≤ 3*(2 : ℝ)^(d*(d+1)) := by exact_mod_cast hn
    have hh := Real.log_le_log hnR hpow
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hh
    push_cast at hh
    have h3 : Real.log 3 ≤ 2 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith only [hh]
    nlinarith only [hh,h3,hscale]
  have hnlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hMupper : principal h ≤ (n : ℝ) := by
    have h2 : Real.log 2 ≤ 1 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith only [hh]
    have hh := mul_le_mul_of_nonneg_left h2 hnR.le
    change principal h = _ at hM
    rw [hM]
    linarith only [hh,hnlog]
  have h2n : 2*(n : ℝ) ≤ ε⁻¹ := by
    apply (Real.log_le_log_iff (by positivity : (0 : ℝ) < 2*(n : ℝ)) (inv_pos.mpr hε)).mp
    rw [Real.log_mul (by norm_num) hnR.ne']
    change Real.log 2+Real.log (n : ℝ) ≤ L
    have h2 : Real.log 2 ≤ 1 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith only [hh]
    linarith only [hlogupper,h2,hL]
  have hpad : principal h ≤ t/ε := by
    apply (le_div_iff₀ hε).mpr
    have hh := mul_le_mul_of_nonneg_left h2n hε.le
    rw [mul_inv_cancel₀ hε.ne'] at hh
    have hm := mul_le_mul_of_nonneg_right hMupper hε.le
    nlinarith only [hh,hm,ht]
  obtain ⟨β,q,hqe,hqD,hqM⟩ := exists_principal_adjustment p (t/ε) hpad
  have hMpos : 0 < principal (encode15 (entropyProfile q)) := by rw [hqM]; positivity
  refine ⟨β,q,hMpos,?_,?_⟩
  · intro i
    rw [hqe i,he i,hqM]
    change t = ε*(t/ε)
    field_simp
  · rw [hqD]
    apply (le_div_iff₀ hMpos).mpr
    rw [hqM]
    have hh := mul_le_mul_of_nonneg_right hroot ht0.le
    have hbound : Real.sqrt L*t/36 ≤ deficit h := by nlinarith only [hh,hratio]
    calc
      ε*Real.sqrt (Real.log ε⁻¹)/36*(t/ε) = Real.sqrt L*t/36 := by
        dsimp only [L]
        field_simp [hε.ne'] <;> ring
      _ ≤ deficit h := hbound

end DiscreteEntropy.Stability
