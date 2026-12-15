/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.EntropySeparatedPoints

/-! A squaring recurrence that separates the logarithmic boundary coordinates. -/
noncomputable section
namespace DiscreteEntropy.Approximation.Separated

def count (D : ℕ) : ℕ := (D+1)^2
def factor (D : ℕ) : ℕ := 2^36*(D+1)^2*(count D+1)^2
def slope (D : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => factor D*(slope D j)^2
def gap (D : ℕ) : ℝ := Real.log ((2*(count D : ℝ))^2)

theorem count_pos (D : ℕ) : 0 < count D := by unfold count; positivity
theorem factor_pos (D : ℕ) : 0 < factor D := by unfold factor; positivity
theorem slope_pos (D j : ℕ) : 0 < slope D j := by
  induction j with
  | zero => simp [slope]
  | succ j ih => rw [slope]; exact mul_pos (factor_pos D) (pow_pos ih _)

theorem slope_mono (D : ℕ) : Monotone (slope D) := by
  apply monotone_nat_of_le_succ
  intro j
  have hf := factor_pos D
  have hs := slope_pos D j
  rw [slope]
  nlinarith only [hf,hs,Nat.mul_le_mul_right ((slope D j)^2) hf]

theorem factor_log_bounds (D : ℕ) :
    16+gap D ≤ Real.log (factor D : ℝ) ∧
    Real.log (factor D : ℝ) ≤ 36+2*(D : ℝ)+2*(count D : ℝ) ∧
    4099+(D : ℝ)*(92+4*D+4*count D)+4*count D ≤ (factor D : ℝ)/10 := by
  have hN : (1 : ℝ) ≤ count D := by exact_mod_cast count_pos D
  have hN0 : (0 : ℝ) < count D := by linarith
  have h2 : (1/2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2u : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hd0 : 0 ≤ Real.log ((D : ℝ)+1) := Real.log_nonneg (by
    have := Nat.cast_nonneg D (α := ℝ); linarith)
  have hd : Real.log ((D : ℝ)+1) ≤ D := by
    have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < (D : ℝ)+1)
    linarith
  have hn : Real.log ((count D : ℝ)+1) ≤ count D := by
    have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < (count D : ℝ)+1)
    linarith
  have hnlo : Real.log (count D : ℝ) ≤ Real.log ((count D : ℝ)+1) :=
    Real.log_le_log hN0 (by linarith)
  have hid : (factor D : ℝ) = (2 : ℝ)^36*((D : ℝ)+1)^2*((count D : ℝ)+1)^2 := by
    simp only [factor,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  have hlog : Real.log (factor D : ℝ) =
      36*Real.log 2+2*Real.log ((D : ℝ)+1)+2*Real.log ((count D : ℝ)+1) := by
    rw [hid,Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow,Nat.cast_ofNat]
  have hg : gap D = 2*Real.log 2+2*Real.log (count D : ℝ) := by
    rw [gap,Real.log_pow,Real.log_mul (by norm_num) hN0.ne']
    norm_num
    ring
  refine ⟨by rw [hlog,hg]; linarith,by rw [hlog]; linarith,?_⟩
  rw [hid]
  have hh : 0 ≤ (2 : ℝ)^36*((D : ℝ)+1)^2*((count D : ℝ)+1)^2/10-
      (4099+(D : ℝ)*(92+4*D+4*count D)+4*count D) := by
    ring_nf
    positivity
  linarith only [hh]

theorem gap_bounds (D : ℕ) : 0 ≤ gap D ∧ gap D ≤ 4*(count D : ℝ) := by
  have hN : (1 : ℝ) ≤ count D := by exact_mod_cast count_pos D
  have hpos : 0 < 2*(count D : ℝ) := by positivity
  constructor
  · apply Real.log_nonneg
    nlinarith only [hN]
  · have hh := Real.log_le_sub_one_of_pos hpos
    rw [gap,Real.log_pow]
    norm_num
    linarith

/-- The scalar estimates are uniform in the actual boundary points. -/
theorem logarithmic_step (D R : ℕ) (hR : 1 ≤ R)
    (A B A' B' : ℝ)
    (ha : A ≤ 4096*(R : ℝ)^2) (hb0 : 0 ≤ B)
    (hb : B ≤ 16+2*Real.log (R : ℝ))
    (ha' : ((factor D*R^2 : ℕ) : ℝ)/10-3 ≤ A')
    (hb'lo : Real.log ((factor D*R^2 : ℕ) : ℝ) ≤ B')
    (hb' : B' ≤ 16+2*Real.log ((factor D*R^2 : ℕ) : ℝ)) :
    gap D ≤ B'-B ∧ gap D ≤ A'-A-(D : ℝ)*(B'-B) := by
  have hr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hr0 : (0 : ℝ) < R := by linarith
  have hr2 : (1 : ℝ) ≤ (R : ℝ)^2 := by nlinarith only [hr]
  have hrle : (R : ℝ) ≤ (R : ℝ)^2 := by nlinarith only [hr]
  have hf0 : (0 : ℝ) < factor D := by exact_mod_cast factor_pos D
  have hlog : Real.log ((factor D*R^2 : ℕ) : ℝ) =
      Real.log (factor D : ℝ)+2*Real.log (R : ℝ) := by
    push_cast
    rw [Real.log_mul hf0.ne' (by positivity),Real.log_pow]
    norm_num
  obtain ⟨hfl,hfu,hfc⟩ := factor_log_bounds D
  obtain ⟨hg0,hgu⟩ := gap_bounds D
  constructor
  · rw [hlog] at hb'lo
    linarith only [hb,hb'lo,hfl]
  · have hlogR := Real.log_le_sub_one_of_pos hr0
    have hbn : B' ≤ (92+4*(D : ℝ)+4*count D)*(R : ℝ)^2 := by
      rw [hlog] at hb'
      have hmul := mul_le_mul_of_nonneg_left hr2
        (by positivity : (0 : ℝ) ≤ 88+4*(D : ℝ)+4*count D)
      nlinarith only [hb',hfu,hlogR,hrle,hmul]
    have hDb := mul_le_mul_of_nonneg_left hbn (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
    have hDB := mul_nonneg (Nat.cast_nonneg D : (0 : ℝ) ≤ D) hb0
    have hfactor := mul_le_mul_of_nonneg_right hfc (sq_nonneg (R : ℝ))
    have hNfactor := mul_le_mul_of_nonneg_left hr2 (by positivity : (0 : ℝ) ≤ 4*count D)
    push_cast at ha'
    nlinarith only [ha',ha,hDb,hDB,hfactor,hNfactor,hr2,hgu]

end DiscreteEntropy.Approximation.Separated
