/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.ConvexPolygonGeometry
import Mathlib.Algebra.Order.Floor.Semiring

/-! A finite net on the four sides of the outer square. -/
noncomputable section
open Set Metric
namespace DiscreteEntropy.Approximation.Polygon

abbrev GridIndex (q : ℕ) := Fin 4 × Fin (6*q+1)

def gridPoint (q : ℕ) (v : GridIndex q) : Plane :=
  let t := (v.2 : ℕ)/(q : ℝ)-3
  ![![-3,t],![3,t],![t,-3],![t,3]] v.1

theorem gridIndex_card (q : ℕ) : Fintype.card (GridIndex q) = 24*q+4 := by
  simp only [GridIndex,Fintype.card_prod,Fintype.card_fin]
  omega

theorem interval_grid (q : ℕ) (hq : 1 ≤ q) (x : ℝ) (hx : -3 ≤ x ∧ x ≤ 3) :
    ∃ k : Fin (6*q+1), |(k : ℕ)/(q : ℝ)-3-x| ≤ (q : ℝ)⁻¹ := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hv : 0 ≤ (q : ℝ)*(x+3) := mul_nonneg hqR.le (by linarith only [hx.1])
  let k := ⌊(q : ℝ)*(x+3)⌋₊
  have hk : k ≤ 6*q := by
    apply Nat.floor_le_of_le
    push_cast
    nlinarith only [hqR,mul_le_mul_of_nonneg_left hx.2 hqR.le]
  have hlo := Nat.floor_le hv
  have hhi := Nat.lt_floor_add_one ((q : ℝ)*(x+3))
  refine ⟨⟨k,by omega⟩,?_⟩
  have hd : (k : ℝ)/(q : ℝ) ≤ x+3 := by
    apply (div_le_iff₀ hqR).mpr
    simpa only [k,mul_comm] using hlo
  have hu : x+3-(k : ℝ)/(q : ℝ) ≤ (q : ℝ)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hqR).mpr
    rw [sub_mul,div_mul_cancel₀ _ hqR.ne']
    dsimp [k]
    linarith only [hhi]
  change |(k : ℝ)/(q : ℝ)-3-x| ≤ _
  rw [abs_of_nonpos (by linarith only [hd])]
  linarith only [hu]

theorem euclid_shared_coordinate (x y : Plane) (i : Fin 2) (δ : ℝ)
    (hδ : 0 ≤ δ) (hi : x i = y i)
    (hother : ∀ j, j ≠ i → |x j-y j| ≤ δ) : euclid (x-y) ≤ δ := by
  have he := euclid_sq (x-y)
  have hn := euclid_nonneg (x-y)
  fin_cases i
  · change x 0 = y 0 at hi
    have h := hother 1 (by decide)
    have hs := (sq_le_sq₀ (abs_nonneg (x 1-y 1)) hδ).mpr h
    rw [sq_abs] at hs
    simp only [Pi.sub_apply,hi,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] at he
    nlinarith only [he,hs,hn,hδ]
  · change x 1 = y 1 at hi
    have h := hother 0 (by decide)
    have hs := (sq_le_sq₀ (abs_nonneg (x 0-y 0)) hδ).mpr h
    rw [sq_abs] at hs
    simp only [Pi.sub_apply,hi,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at he
    nlinarith only [he,hs,hn,hδ]

/-- At most 24*q+4 grid points approximate the whole outer square boundary. -/
theorem grid_near_boundary (q : ℕ) (hq : 1 ≤ q) (w : Plane) (hw : ‖w‖ = 3) :
    ∃ v : GridIndex q, euclid (gridPoint q v-w) ≤ (q : ℝ)⁻¹ := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hb (i : Fin 2) : -3 ≤ w i ∧ w i ≤ 3 := by
    have hh := norm_le_pi_norm w i
    rw [Real.norm_eq_abs,hw] at hh
    exact abs_le.mp hh
  obtain ⟨i,hi⟩ := (IsGreatest.pi_norm w).1
  change ‖w i‖ = ‖w‖ at hi
  rw [Real.norm_eq_abs,hw] at hi
  have hisign : w i = -3 ∨ w i = 3 := by
    rcases le_total (w i) 0 with h | h
    · rw [abs_of_nonpos h] at hi; left; linarith only [hi]
    · rw [abs_of_nonneg h] at hi; exact Or.inr hi
  fin_cases i
  · change w 0 = -3 ∨ w 0 = 3 at hisign
    obtain ⟨k,hk⟩ := interval_grid q hq (w 1) (hb 1)
    rcases hisign with h | h
    · refine ⟨(0,k),euclid_shared_coordinate _ w 0 _ (inv_nonneg.mpr hqR.le) ?_ ?_⟩
      · simpa [gridPoint] using h.symm
      · intro j hj
        fin_cases j
        · exact False.elim (hj rfl)
        · simpa [gridPoint] using hk
    · refine ⟨(1,k),euclid_shared_coordinate _ w 0 _ (inv_nonneg.mpr hqR.le) ?_ ?_⟩
      · simpa [gridPoint] using h.symm
      · intro j hj
        fin_cases j
        · exact False.elim (hj rfl)
        · simpa [gridPoint] using hk
  · change w 1 = -3 ∨ w 1 = 3 at hisign
    obtain ⟨k,hk⟩ := interval_grid q hq (w 0) (hb 0)
    rcases hisign with h | h
    · refine ⟨(2,k),euclid_shared_coordinate _ w 1 _ (inv_nonneg.mpr hqR.le) ?_ ?_⟩
      · simpa [gridPoint] using h.symm
      · intro j hj
        fin_cases j
        · simpa [gridPoint] using hk
        · exact False.elim (hj rfl)
    · refine ⟨(3,k),euclid_shared_coordinate _ w 1 _ (inv_nonneg.mpr hqR.le) ?_ ?_⟩
      · simpa [gridPoint] using h.symm
      · intro j hj
        fin_cases j
        · simpa [gridPoint] using hk
        · exact False.elim (hj rfl)

end DiscreteEntropy.Approximation.Polygon
