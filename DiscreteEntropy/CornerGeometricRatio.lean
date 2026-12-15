/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.CornerGeometricWeights

/-! Uniform comparison of the positive and negative geometric-grid weights. -/
noncomputable section
open scoped BigOperators Classical
open Finset Polynomial
namespace DiscreteEntropy.Approximation.Corner.SignGrid.Geometric

def loss (j k : ℕ) : ℝ :=
  (1/8)*(1/2)^(if k<j then j-1-k else k-j)

theorem half_sum_lt_two (n : ℕ) : ∑ k ∈ range n, (1/2 : ℝ)^k < 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    simp_rw [pow_succ,← sum_mul]
    norm_num only [pow_zero]
    linarith only [ih]

theorem loss_sum_lt_half (d j : ℕ) (hj : j≤d) :
    ∑ k ∈ range d, loss j k < 1/2 := by
  have hleft : ∑ k ∈ range j, loss j k =
      (1/8 : ℝ)*∑ k ∈ range j, (1/2 : ℝ)^k := by
    calc
      _ = (1/8 : ℝ)*∑ k ∈ range j, (1/2 : ℝ)^(j-1-k) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k hk
        simp [loss,mem_range.mp hk]
      _ = _ := by rw [sum_range_reflect]
  have hright : ∑ k ∈ range (d-j), loss j (j+k) =
      (1/8 : ℝ)*∑ k ∈ range (d-j), (1/2 : ℝ)^k := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    simp [loss,show ¬j+k<j by omega]
  have hsplit : ∑ k ∈ range d, loss j k =
      (∑ k ∈ range j, loss j k)+(∑ k ∈ range (d-j), loss j (j+k)) := by
    rw [← sum_range_add,show j+(d-j)=d by omega]
  rw [hsplit,hleft,hright]
  linarith only [half_sum_lt_two j,half_sum_lt_two (d-j)]

theorem loss_bounds (j k : ℕ) : 0≤loss j k ∧ loss j k≤1 := by
  constructor
  · unfold loss; positivity
  · have hh := pow_le_one₀ (n := if k<j then j-1-k else k-j)
      (by norm_num : (0 : ℝ)≤1/2) (by norm_num : (1/2 : ℝ)≤1)
    unfold loss
    linarith only [hh]

theorem elementary_ratio_bound (n : ℕ) :
    1-(1/8 : ℝ)*(1/2)^n ≤ (16*256^n-1)/(16*256^n+1) := by
  have hpow : (1 : ℝ)≤(1/2 : ℝ)^n*256^n := by
    rw [← mul_pow]
    exact one_le_pow₀ (by norm_num : (1 : ℝ)≤(1/2)*256)
  have hnonneg : (0 : ℝ)≤(1/2 : ℝ)^n := by positivity
  apply (le_div_iff₀ (by positivity : (0 : ℝ)<16*256^n+1)).mpr
  nlinarith only [hpow,hnonneg]

theorem ratio_scale (c t : ℝ) (hc : 0<c) (ht : 1≤t) :
    |c*t-c|/(c*t+c) = (t-1)/(t+1) := by
  have hct : 0≤c*t-c := by nlinarith only [hc,ht]
  rw [abs_of_nonneg hct]
  have hden : c*t+c≠0 := ne_of_gt (by nlinarith only [hc,ht])
  have htden : t+1≠0 := ne_of_gt (by linarith only [ht])
  field_simp

theorem factor_ratio_bound (d : ℕ) (j : Fin (d+1)) (k : Fin d) :
    1-loss j.val k.val ≤ |grid d j-midpoint d k|/(grid d j+midpoint d k) := by
  by_cases hk : k.val<j.val
  · let n := j.val-1-k.val
    have he : grid d j = midpoint d k*(16*256^n) := by
      dsimp [grid,midpoint]
      rw [show j.val=k.val+1+n by dsimp [n]; omega,pow_add,pow_succ]
      ring
    rw [he]
    rw [ratio_scale (midpoint d k) (16*256^n) (by unfold midpoint; positivity) (by
      have hh := one_le_pow₀ (by norm_num : (1 : ℝ)≤256) (n := n)
      linarith only [hh])]
    simpa [loss,hk,n] using elementary_ratio_bound n
  · let n := k.val-j.val
    have he : midpoint d k = grid d j*(16*256^n) := by
      dsimp [grid,midpoint]
      rw [show k.val=j.val+n by dsimp [n]; omega,pow_add]
      ring
    rw [he,abs_sub_comm,add_comm (grid d j)]
    rw [ratio_scale (grid d j) (16*256^n) (grid_pos d j) (by
      have hh := one_le_pow₀ (by norm_num : (1 : ℝ)≤256) (n := n)
      linarith only [hh])]
    simpa [loss,hk,n] using elementary_ratio_bound n

theorem one_sub_sum_le_product {I : Type*} (s : Finset I) (e : I → ℝ)
    (he : ∀ i ∈ s, 0≤e i ∧ e i≤1) :
    1-∑ i ∈ s, e i ≤ ∏ i ∈ s, (1-e i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hei := he i (mem_insert_self i s)
    have hes := fun j hj => he j (mem_insert_of_mem hj)
    have hsum : 0≤∑ j ∈ s, e j := sum_nonneg fun j hj => (hes j hj).1
    have hprod := mul_le_mul_of_nonneg_left (ih hes) (sub_nonneg.mpr hei.2)
    have hcross := mul_nonneg hei.1 hsum
    rw [sum_insert hi,prod_insert hi]
    nlinarith only [hprod,hcross]

theorem product_ratio_lower (d : ℕ) (j : Fin (d+1)) :
    (1/2 : ℝ)≤∏ k : Fin d,
      (|grid d j-midpoint d k|/(grid d j+midpoint d k)) := by
  have hsum : (∑ k : Fin d, loss j.val k.val)<1/2 := by
    simpa only [Fin.sum_univ_eq_sum_range] using loss_sum_lt_half d j.val (by omega)
  have hprod := one_sub_sum_le_product univ (fun k : Fin d => loss j.val k.val)
    (fun k _ => loss_bounds j.val k.val)
  calc
    _ ≤ 1-∑ k : Fin d, loss j.val k.val := by linarith only [hsum]
    _ ≤ ∏ k : Fin d, (1-loss j.val k.val) := hprod
    _ ≤ _ := prod_le_prod (fun k _ => sub_nonneg.mpr (loss_bounds j.val k.val).2)
      (fun k _ => factor_ratio_bound d j k)

theorem numerator_abs_ratio (d : ℕ) (j : Fin (d+1)) :
    |(numerator d).eval (-grid d j)| ≤ 2*|(numerator d).eval (grid d j)| := by
  have hplus : 0 < ∏ k : Fin d, (grid d j+midpoint d k) := by
    apply prod_pos
    intro k _
    exact add_pos (grid_pos d j) (by unfold midpoint; positivity)
  have hh := product_ratio_lower d j
  rw [prod_div_distrib] at hh
  have he := (le_div_iff₀ hplus).mp hh
  have hneg : |(numerator d).eval (-grid d j)| = ∏ k : Fin d, (grid d j+midpoint d k) := by
    rw [numerator,eval_prod,abs_prod]
    apply prod_congr rfl
    intro k _
    simp only [eval_sub,eval_X,eval_C]
    rw [show -grid d j-midpoint d k = -(grid d j+midpoint d k) by ring,abs_neg,
      abs_of_pos (add_pos (grid_pos d j) (by unfold midpoint; positivity))]
  have hpos : |(numerator d).eval (grid d j)| =
      ∏ k : Fin d, |grid d j-midpoint d k| := by
    rw [numerator,eval_prod,abs_prod]
    apply prod_congr rfl
    intro k _
    simp
  rw [hneg,hpos]
  linarith only [he]

theorem weight_comparison (d : ℕ) (j : Fin (d+1)) :
    |weight d (true,j)| ≤ 2*weight d (false,j) := by
  have hh := div_le_div_of_nonneg_right (numerator_abs_ratio d j)
    (abs_nonneg (denominator d (false,j)))
  have habs : |weight d (true,j)| ≤ 2*|weight d (false,j)| := by
    simpa only [weight,node,Bool.false_eq_true,if_true,if_false,abs_div,denominator_neg_formula,abs_neg,mul_div_assoc] using hh
  rwa [abs_of_pos (weight_pos d j)] at habs

end DiscreteEntropy.Approximation.Corner.SignGrid.Geometric
