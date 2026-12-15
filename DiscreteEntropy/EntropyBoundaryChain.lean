/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.SeparatedRateConstants

/-! A coefficient-independent sequence of actual entropy boundary points. -/
noncomputable section
namespace DiscreteEntropy.Approximation.Separated

theorem gap_between (f : ℕ → ℝ) (g : ℝ) (hg : 0 ≤ g)
    (hs : ∀ i, g ≤ f (i+1)-f i) {i j : ℕ} (hij : i < j) :
    g ≤ f j-f i := by
  have hm : Monotone f := by
    apply monotone_nat_of_le_succ
    intro k
    linarith only [hg,hs k]
  have hnext := hm (show i+1 ≤ j by omega)
  linarith only [hs i,hnext]

theorem exists_boundary_chain (D : ℕ) :
    ∃ z : ℕ → (Fin 2 → ℝ),
      (∀ j, z j ∈ GMMCone.projection ∧ z j ∈ frontier GMMCone.projection ∧
        ((2 : ℝ)^(4096*slope D j*slope D j))⁻¹ ≤ z j 0 ∧
        0 < z j 0 ∧ z j 0 ≤ z j 1 ∧ z j 1 ≤ 1) ∧
      (∀ i j, i < j → gap D ≤ tilt (z j)-tilt (z i) ∧
        gap D ≤ height (z j)-height (z i)-(D : ℝ)*(tilt (z j)-tilt (z i))) := by
  choose z hz hf hbeta hx hxy hy hA0 hA hAlo hB0 hBlo hB using
    (fun j => boundary_log_bounds (slope D j) (slope_pos D j))
  have hstep (j : ℕ) : gap D ≤ tilt (z (j+1))-tilt (z j) ∧
      gap D ≤ height (z (j+1))-height (z j)-(D : ℝ)*(tilt (z (j+1))-tilt (z j)) := by
    apply logarithmic_step D (slope D j) (slope_pos D j)
      (height (z j)) (tilt (z j)) (height (z (j+1))) (tilt (z (j+1)))
      (hA j) (hB0 j) (hB j)
    · simpa only [slope] using hAlo (j+1)
    · simpa only [slope] using hBlo (j+1)
    · simpa only [slope] using hB (j+1)
  refine ⟨z,fun j => ⟨hz j,hf j,hbeta j,hx j,hxy j,hy j⟩,?_⟩
  intro i j hij
  constructor
  · exact gap_between (fun k => tilt (z k)) (gap D) (gap_bounds D).1
      (fun k => (hstep k).1) hij
  · have hh := gap_between (fun k => height (z k)-(D : ℝ)*tilt (z k))
      (gap D) (gap_bounds D).1 (fun k => by
        have hs := (hstep k).2
        nlinarith only [hs]) hij
    nlinarith only [hh]

def beta (D : ℕ) : ℝ := ((2 : ℝ)^(4096*slope D (count D)*slope D (count D)))⁻¹
def margin (D : ℕ) : ℝ := beta D^D

theorem beta_pos (D : ℕ) : 0 < beta D := by unfold beta; positivity
theorem beta_le_one (D : ℕ) : beta D ≤ 1 := by
  unfold beta
  apply (inv_le_one₀ (by positivity)).mpr
  exact one_le_pow₀ (by norm_num)
theorem margin_pos (D : ℕ) : 0 < margin D := pow_pos (beta_pos D) _
theorem margin_le_one (D : ℕ) : margin D ≤ 1 :=
  pow_le_one₀ (beta_pos D).le (beta_le_one D)

theorem beta_le_coordinate (D j : ℕ) (hj : j ≤ count D) (x : ℝ)
    (hx : ((2 : ℝ)^(4096*slope D j*slope D j))⁻¹ ≤ x) : beta D ≤ x := by
  have hs := slope_mono D hj
  have he : 4096*slope D j*slope D j ≤ 4096*slope D (count D)*slope D (count D) := by
    gcongr
  have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he
  have hi := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2^(4096*slope D j*slope D j)) hp
  have hbase : beta D ≤ ((2 : ℝ)^(4096*slope D j*slope D j))⁻¹ := by
    simpa only [beta,one_div] using hi
  exact hbase.trans hx

end DiscreteEntropy.Approximation.Separated
