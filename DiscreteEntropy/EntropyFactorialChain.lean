/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.LocalizedSphereBoundary
import DiscreteEntropy.EntropyBoundaryChain
import Mathlib.Data.Nat.Factorial.Basic

/-! A factorial boundary scale.
All boundary points belong to the actual normalized entropy projection. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace DiscreteEntropy.Approximation.FactorialRate
open Separated

def factor (D : ℕ) : ℕ := 2^48*(D+1)^4*(count D+1)^4
def heightFactor (D : ℕ) : ℕ := 512*(51+4*D+4*count D)
def ratioFactor (D : ℕ) : ℕ := 30+10*heightFactor D
def slope (D : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => factor D*(j+1)^2*slope D j

theorem factor_pos (D : ℕ) : 0<factor D := by unfold factor; positivity
theorem heightFactor_pos (D : ℕ) : 0<heightFactor D := by unfold heightFactor; positivity
theorem ratioFactor_pos (D : ℕ) : 0<ratioFactor D := by unfold ratioFactor; positivity
theorem slope_pos (D j : ℕ) : 0<slope D j := by
  induction j with
  | zero => simp [slope]
  | succ j ih => rw [slope]; exact mul_pos (mul_pos (factor_pos D) (by positivity)) ih

theorem slope_mono (D : ℕ) : Monotone (slope D) := by
  apply monotone_nat_of_le_succ
  intro j
  have hf := factor_pos D
  have hj : 1≤(j+1)^2 := one_le_pow₀ (by omega)
  rw [slope]
  nlinarith only [Nat.mul_le_mul hf hj,
    Nat.mul_le_mul_right (slope D j) (show 1≤factor D*(j+1)^2 from by nlinarith only [hf,hj])]

theorem slope_eq (D j : ℕ) : slope D j=(factor D)^j*(Nat.factorial j)^2 := by
  induction j with
  | zero => simp [slope]
  | succ j ih => rw [slope,ih,pow_succ,Nat.factorial_succ]; ring

theorem factor_log_upper (D : ℕ) :
    Real.log (factor D : ℝ)≤48+4*(D : ℝ)+4*count D := by
  have hl2 : Real.log 2≤1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)
    linarith only [hh]
  have hd := Real.log_le_sub_one_of_pos (by positivity : 0<(D : ℝ)+1)
  have hn := Real.log_le_sub_one_of_pos (by positivity : 0<(count D : ℝ)+1)
  unfold factor
  push_cast
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow,Nat.cast_ofNat]
  have hc : Real.log (281474976710656 : ℝ)=48*Real.log 2 := by
    rw [show (281474976710656 : ℝ)=(2 : ℝ)^48 by norm_num,Real.log_pow]
    norm_num
  rw [hc]
  linarith only [hl2,hd,hn]

theorem constants (D : ℕ) :
    (2*(count D : ℝ))^2*(ratioFactor D : ℝ)≤factor D ∧
    (heightFactor D : ℝ)+4*(D : ℝ)*(ratioFactor D+52+4*D+4*count D)+
      4*count D+3≤(factor D : ℝ)/10 := by
  constructor
  all_goals
    simp only [factor,ratioFactor,heightFactor,Separated.count]
    push_cast
    apply sub_nonneg.mp
    ring_nf
    positivity

theorem slope_log_upper (D j : ℕ) :
    Real.log (slope D j : ℝ)≤
      (j : ℝ)*(Real.log (factor D : ℝ)+2*Real.log ((j : ℝ)+1)) := by
  have hf : (0 : ℝ)<factor D := by exact_mod_cast factor_pos D
  have hj : (0 : ℝ)<Nat.factorial j := by exact_mod_cast Nat.factorial_pos j
  have hpow : (Nat.factorial j : ℝ)≤((j : ℝ)+1)^j := by
    have hh := (Nat.factorial_le_pow j).trans
      (Nat.pow_le_pow_left (show j≤j+1 by omega) j)
    exact_mod_cast hh
  have hl := Real.log_le_log hj hpow
  rw [Real.log_pow] at hl
  rw [slope_eq]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  nlinarith only [hl]

theorem slope_log_quadratic (D j : ℕ) :
    1+Real.log (slope D j : ℝ)≤
      (51+4*(D : ℝ)+4*count D)*((j : ℝ)+1)^2 := by
  have hj : 0≤(j : ℝ) := Nat.cast_nonneg j
  have hD : 0≤(D : ℝ) := Nat.cast_nonneg D
  have hN : 0≤(count D : ℝ) := Nat.cast_nonneg _
  have hs := slope_log_upper D j
  have hf := factor_log_upper D
  have hl := Real.log_le_sub_one_of_pos (by positivity : 0<(j : ℝ)+1)
  have hfm := mul_le_mul_of_nonneg_left hf hj
  have hlm := mul_le_mul_of_nonneg_left hl hj
  have hrest : 0≤(51+4*(D : ℝ)+4*count D)*((j : ℝ)+1)^2-
      (1+(j : ℝ)*(48+4*D+4*count D)+2*(j : ℝ)^2) := by
    ring_nf
    positivity
  nlinarith only [hs,hfm,hlm,hrest]

theorem scaled_height_bound (D j : ℕ) (A : ℝ)
    (hA : A≤512*(slope D j : ℝ)*(1+Real.log (slope D j : ℝ))) :
    A≤(heightFactor D : ℝ)*(slope D j : ℝ)*((j : ℝ)+1)^2 := by
  have hh := mul_le_mul_of_nonneg_left (slope_log_quadratic D j)
    (show 0≤512*(slope D j : ℝ) by positivity)
  unfold heightFactor
  push_cast
  nlinarith only [hA,hh]

theorem ratio_bound (D j : ℕ) (A r : ℝ)
    (ha : A≤(heightFactor D : ℝ)*(slope D j : ℝ)*((j : ℝ)+1)^2)
    (hr : r≤10*(3+A)) :
    r≤(ratioFactor D : ℝ)*(slope D j : ℝ)*((j : ℝ)+1)^2 := by
  have hs : (1 : ℝ) ≤ slope D j := by exact_mod_cast slope_pos D j
  have hj : (1 : ℝ)≤((j : ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg j (α := ℝ)]
  have hp := mul_le_mul hs hj (by norm_num) (by positivity : (0 : ℝ) ≤ slope D j)
  unfold ratioFactor
  push_cast
  nlinarith only [ha,hr,hp]

theorem tilt_upper (D j : ℕ) (z : Fin 2 → ℝ) (hx : 0<z 0) (hy : 0<z 1)
    (hr : z 1/z 0≤(ratioFactor D : ℝ)*(slope D j : ℝ)*((j : ℝ)+1)^2) :
    tilt z≤Real.log (ratioFactor D : ℝ)+Real.log (slope D j : ℝ)+
      2*Real.log ((j : ℝ)+1) := by
  have hk : (0 : ℝ)<ratioFactor D := by exact_mod_cast ratioFactor_pos D
  have hs : (0 : ℝ)<slope D j := by exact_mod_cast slope_pos D j
  have hh := Real.log_le_log (div_pos hy hx) hr
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul hk.ne' hs.ne',Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  exact hh

theorem tilt_quadratic (D j : ℕ) (B : ℝ)
    (hb : B≤Real.log (ratioFactor D : ℝ)+Real.log (slope D j : ℝ)+
      2*Real.log ((j : ℝ)+1)) :
    B≤(ratioFactor D+52+4*(D : ℝ)+4*count D)*((j : ℝ)+1)^2 := by
  have hk : (0 : ℝ)<ratioFactor D := by exact_mod_cast ratioFactor_pos D
  have hK := Real.log_le_sub_one_of_pos hk
  have hs := slope_log_quadratic D j
  have hj := Real.log_le_sub_one_of_pos (by positivity : 0<(j : ℝ)+1)
  have hsq : (1 : ℝ)≤((j : ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg j (α := ℝ)]
  have hm := mul_le_mul_of_nonneg_left hsq hk.le
  nlinarith only [hb,hK,hs,hj,hm,Nat.cast_nonneg j (α := ℝ)]

/-- The same monomial separation as before, with factorial-scale slopes. -/
theorem logarithmic_step (D j : ℕ) (A B A' B' : ℝ)
    (ha : A≤(heightFactor D : ℝ)*(slope D j : ℝ)*((j : ℝ)+1)^2)
    (hb0 : 0≤B)
    (hb : B≤Real.log (ratioFactor D : ℝ)+Real.log (slope D j : ℝ)+
      2*Real.log ((j : ℝ)+1))
    (ha' : (slope D (j+1) : ℝ)/10-3≤A')
    (hb'lo : Real.log (slope D (j+1) : ℝ)≤B')
    (hb' : B'≤Real.log (ratioFactor D : ℝ)+Real.log (slope D (j+1) : ℝ)+
      2*Real.log ((j : ℝ)+2)) :
    gap D≤B'-B ∧ gap D≤A'-A-(D : ℝ)*(B'-B) := by
  have hf : (0 : ℝ)<factor D := by exact_mod_cast factor_pos D
  have hk : (0 : ℝ)<ratioFactor D := by exact_mod_cast ratioFactor_pos D
  have hs : (1 : ℝ) ≤ slope D j := by exact_mod_cast slope_pos D j
  have hs0 : (0 : ℝ)<slope D j := by linarith only [hs]
  have hn : (0 : ℝ)<count D := by exact_mod_cast count_pos D
  have hlog : Real.log (slope D (j+1) : ℝ)=Real.log (factor D : ℝ)+
      2*Real.log ((j : ℝ)+1)+Real.log (slope D j : ℝ) := by
    rw [slope]
    push_cast
    rw [Real.log_mul (by positivity) hs0.ne',
      Real.log_mul hf.ne' (by positivity),Real.log_pow]
    norm_num
  obtain ⟨hc1,hc2⟩ := constants D
  constructor
  · have hn2 : 0<(2*(count D : ℝ))^2 := pow_pos (mul_pos (by norm_num) hn) 2
    have hh := Real.log_le_log (mul_pos hn2 hk) hc1
    rw [Real.log_mul hn2.ne' hk.ne'] at hh
    rw [hlog] at hb'lo
    change Real.log ((2*(count D : ℝ))^2)≤_
    linarith only [hh,hb,hb'lo]
  · have hquad : B'≤(ratioFactor D+52+4*(D : ℝ)+4*count D)*((j : ℝ)+2)^2 := by
      have hh := tilt_quadratic D (j+1) B' (by simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using hb')
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using hh
    have hj : 0≤(j : ℝ) := Nat.cast_nonneg j
    have hj1 : (1 : ℝ)≤((j : ℝ)+1)^2 := by nlinarith only [hj]
    have hj2 : ((j : ℝ)+2)^2≤4*((j : ℝ)+1)^2 := by nlinarith only [hj,sq_nonneg (j : ℝ)]
    have hC : 0≤(ratioFactor D+52+4*(D : ℝ)+4*count D) := by
      linarith only [hk,Nat.cast_nonneg D (α := ℝ),hn]
    have hB := hquad.trans (mul_le_mul_of_nonneg_left hj2 hC)
    have hD : 0≤(D : ℝ) := Nat.cast_nonneg D
    have hDB := mul_le_mul_of_nonneg_left hB hD
    have hDB0 := mul_nonneg hD hb0
    have hprod : (1 : ℝ)≤(slope D j : ℝ)*((j : ℝ)+1)^2 := by nlinarith only [hs,hj1,mul_le_mul hs hj1 (by norm_num) hs0.le]
    have hc := mul_le_mul_of_nonneg_right hc2
      (show 0≤(slope D j : ℝ)*((j : ℝ)+1)^2 by positivity)
    have hdscale := mul_le_mul_of_nonneg_left hs
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ)≤4) hD) hC)
        (sq_nonneg ((j : ℝ)+1)))
    have hgscale := mul_le_mul_of_nonneg_left hprod
      (show 0≤4*(count D : ℝ)+3 by positivity)
    have hgap := (gap_bounds D).2
    rw [slope] at ha'
    push_cast at ha'
    nlinarith only [ha',ha,hDB,hDB0,hc,hdscale,hgscale,hgap]

theorem exists_boundary_chain (D : ℕ) :
    ∃ z : ℕ → (Fin 2 → ℝ),
      (∀ j, z j ∈ GMMCone.projection ∧ z j ∈ frontier GMMCone.projection ∧
        0<z j 0 ∧ z j 0≤z j 1 ∧ z j 1≤1 ∧
        height (z j)≤(heightFactor D : ℝ)*(slope D j : ℝ)*((j : ℝ)+1)^2) ∧
      (∀ i j, i<j → gap D≤tilt (z j)-tilt (z i) ∧
        gap D≤height (z j)-height (z i)-(D : ℝ)*(tilt (z j)-tilt (z i))) := by
  choose z hz hf hx hxy hy hA0 hA hAlo hB0 hBlo hratio using
    (fun j => LocalizedSphere.boundary_log_bounds (slope D j) (slope_pos D j))
  have ha j := scaled_height_bound D j (height (z j)) (hA j)
  have hb j := tilt_upper D j (z j) (hx j) ((hx j).trans_le (hxy j))
    (ratio_bound D j _ _ (ha j) (hratio j))
  have hstep (j : ℕ) : gap D≤tilt (z (j+1))-tilt (z j) ∧
      gap D≤height (z (j+1))-height (z j)-(D : ℝ)*(tilt (z (j+1))-tilt (z j)) := by
    apply logarithmic_step D j _ _ _ _ (ha j) (hB0 j) (hb j) (hAlo (j+1)) (hBlo (j+1))
    simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using hb (j+1)
  refine ⟨z,fun j => ⟨hz j,hf j,hx j,hxy j,hy j,ha j⟩,?_⟩
  intro i j hij
  constructor
  · exact gap_between (fun k => tilt (z k)) (gap D) (gap_bounds D).1
      (fun k => (hstep k).1) hij
  · have hh := gap_between (fun k => height (z k)-(D : ℝ)*tilt (z k))
      (gap D) (gap_bounds D).1 (fun k => by
        have hs := (hstep k).2
        nlinarith only [hs]) hij
    nlinarith only [hh]

end DiscreteEntropy.Approximation.FactorialRate
