/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.RSQuantitativeWitness
import DiscreteEntropy.EffectivePolynomialGap

/-! Explicit integer constants for the quantitative entropy approximation floor. -/
noncomputable section
namespace DiscreteEntropy.Approximation.Rate

def count (D : ℕ) : ℕ := (D+1)^2
def powerConstant (D : ℕ) : ℕ := 4*10^(D+2)*(D+2).factorial
def slope (D B : ℕ) : ℕ := 4*count D*(1+powerConstant D)*B
def scale (D : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => 8*count D*scale D j*(2^(4096*(slope D (scale D j))^2))^D
def threshold (D j : ℕ) : ℝ := (scale D j : ℝ)⁻¹
def beta (D j : ℕ) : ℝ := ((2 : ℝ)^(4096*(slope D (scale D j))^2))⁻¹
def lip (D : ℕ) : ℕ := count D*D*2^D
def accuracy (D : ℕ) : ℝ := (64*(lip D : ℝ)*(scale D (count D) : ℝ))⁻¹

theorem count_pos (D) : 0 < count D := by unfold count; positivity
theorem scale_pos (D j) : 0 < scale D j := by
  induction j with
  | zero => norm_num [scale]
  | succ j ih => simp only [scale]; exact mul_pos (mul_pos (by have := count_pos D; positivity) ih) (by positivity)

theorem scale_mono (D) : Monotone (scale D) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [scale]
  have hN := count_pos D
  calc
    scale D j = 1*scale D j*1 := by ring
    _ ≤ 8*count D*scale D j*(2^(4096*(slope D (scale D j))^2))^D := by
      gcongr
      · omega
      · exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem threshold_pos (D j) : 0 < threshold D j := by
  exact inv_pos.mpr (by exact_mod_cast scale_pos D j)

theorem threshold_antitone (D) : Antitone (threshold D) := by
  intro i j hij
  have hi : (0 : ℝ) < scale D i := by exact_mod_cast scale_pos D i
  have hij' : (scale D i : ℝ) ≤ scale D j := by exact_mod_cast scale_mono D hij
  simpa only [one_div,threshold] using one_div_le_one_div_of_le hi hij'

@[simp] theorem threshold_zero (D) : threshold D 0 = 1 := by simp [threshold,scale]

theorem threshold_le_one (D j) : threshold D j ≤ 1 := by
  simpa using threshold_antitone D (Nat.zero_le j)

theorem slope_pos (D j) : 0 < slope D (scale D j) := by
  unfold slope
  have := count_pos D
  have := scale_pos D j
  positivity

theorem beta_pos (D j) : 0 < beta D j := by unfold beta; positivity

theorem threshold_step (D j) :
    8*(count D : ℝ)*threshold D (j+1) = threshold D j*beta D j^D := by
  have hc : (count D : ℝ) ≠ 0 := by exact_mod_cast (count_pos D).ne'
  have hb : (scale D j : ℝ) ≠ 0 := by exact_mod_cast (scale_pos D j).ne'
  have hp : (2 : ℝ)^(4096*(slope D (scale D j))^2) ≠ 0 := by positivity
  have he : (scale D (j+1) : ℝ) =
      8*(count D : ℝ)*(scale D j : ℝ)*((2 : ℝ)^(4096*(slope D (scale D j))^2))^D := by
    simp only [scale,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  simp only [threshold,beta]
  rw [he]
  rw [inv_pow]
  field_simp

theorem slope_identity (D j) :
    (slope D (scale D j) : ℝ)*threshold D j =
      4*(count D : ℝ)*(1+(powerConstant D : ℝ)) := by
  have hb : (scale D j : ℝ) ≠ 0 := by exact_mod_cast (scale_pos D j).ne'
  simp only [slope,threshold,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  field_simp

theorem uniform_power_upper (D a : ℕ) (ha : a ≤ D)
    (z : Fin 2 → ℝ) (hz : z ∈ GMMCone.projection) (hx : 0 < z 0) :
    z 1^(a+2) ≤ (powerConstant D : ℝ)*z 0^(a+1) := by
  have hb := GMMCone.box_bounds hz
  have hu := logarithmic_power_bound a hx hb.2.1 hb.2.2.1
    (GMMCone.logarithmic_projection hz hx)
  have he : Real.exp 1+1 ≤ (4 : ℝ) := by linarith [Real.exp_one_lt_three]
  have hfac : ((a+2).factorial : ℝ) ≤ (D+2).factorial := by
    exact_mod_cast Nat.factorial_le (by omega : a+2 ≤ D+2)
  have hpow : (10 : ℝ)^(a+2) ≤ 10^(D+2) := by gcongr; norm_num
  have hK : (10 : ℝ)^(a+2)*(a+2).factorial*(Real.exp 1+1) ≤ powerConstant D := by
    calc
      _ ≤ (10 : ℝ)^(D+2)*(D+2).factorial*4 := by gcongr
      _ = _ := by simp only [powerConstant,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]; ring
  exact hu.trans (mul_le_mul_of_nonneg_right hK (pow_nonneg hx.le _))

theorem lip_pos (D : ℕ) (hD : 1 ≤ D) : 0 < lip D := by
  unfold lip
  have := count_pos D
  positivity

theorem accuracy_pos (D : ℕ) (hD : 1 ≤ D) : 0 < accuracy D := by
  have hl : (0 : ℝ) < lip D := by exact_mod_cast lip_pos D hD
  have hb : (0 : ℝ) < scale D (count D) := by exact_mod_cast scale_pos D (count D)
  unfold accuracy
  positivity

theorem accuracy_small (D : ℕ) (hD : 1 ≤ D) : 6*accuracy D < 1 := by
  have hl : (1 : ℝ) ≤ lip D := by exact_mod_cast lip_pos D hD
  have hb : (1 : ℝ) ≤ scale D (count D) := by exact_mod_cast scale_pos D (count D)
  have hp : (0 : ℝ) < 64*(lip D : ℝ)*(scale D (count D) : ℝ) := by positivity
  rw [accuracy,mul_inv_lt_iff₀ hp]
  nlinarith only [hl,hb,mul_le_mul hl hb (by norm_num) (by linarith only [hl])]

theorem accuracy_identity (D : ℕ) (hD : 1 ≤ D) :
    (lip D : ℝ)*(6*accuracy D) = (3/32 : ℝ)*threshold D (count D) := by
  have hl : (lip D : ℝ) ≠ 0 := by exact_mod_cast (lip_pos D hD).ne'
  have hb : (scale D (count D) : ℝ) ≠ 0 := by exact_mod_cast (scale_pos D (count D)).ne'
  simp only [accuracy,threshold]
  field_simp
  ring

end DiscreteEntropy.Approximation.Rate
