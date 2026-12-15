/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.DyadicChebyshev
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Euclidean supporting geometry in fifteen entropy coordinates.
The target may have empty interior.
This module does not assume entropy membership from an outer approximation. -/
noncomputable section
open scoped BigOperators
open Set Metric
namespace DiscreteEntropy.Approximation.FullBase

abbrev Space := Fin 15 → ℝ

def dot (x y : Space) : ℝ := ∑ i, x i*y i
def euclid (x : Space) : ℝ := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 15))‖

theorem dot_inner (x y : Space) : dot x y =
    inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 15)) (WithLp.toLp 2 y) := by
  simp [dot,EuclideanSpace.inner_toLp_toLp,dotProduct,mul_comm]

theorem euclid_nonneg (x : Space) : 0 ≤ euclid x := norm_nonneg _

theorem euclid_sq (x : Space) : euclid x^2 = ∑ i, (x i)^2 := by
  simpa [euclid] using
    (EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 15)))

theorem abs_dot_le (x y : Space) : |dot x y| ≤ euclid x*euclid y := by
  rw [dot_inner]
  exact abs_real_inner_le_norm _ _

theorem norm_le_euclid (x : Space) : ‖x‖ ≤ euclid x := by
  apply (pi_norm_le_iff_of_nonneg (euclid_nonneg x)).mpr
  intro i
  exact PiLp.norm_apply_le (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 15)) i

theorem euclid_smul (a : ℝ) (x : Space) : euclid (a • x) = |a| * euclid x := by
  simp [euclid,WithLp.toLp_smul,norm_smul,Real.norm_eq_abs]

/-- A genuine nearest point supplies the supporting half-space inequality. -/
theorem exists_support (S : Set Space) (hS : IsCompact S) (hne : S.Nonempty)
    (hc : Convex ℝ S) (x : Space) :
    ∃ p ∈ S, ∀ z ∈ S, dot (x-p) (z-p) ≤ 0 := by
  let L : Space ≃L[ℝ] EuclideanSpace ℝ (Fin 15) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 15 => ℝ)).symm
  have hK : IsCompact (L '' S) := hS.image L.continuous
  have hcK : Convex ℝ (L '' S) := hc.linear_image L.toLinearMap
  obtain ⟨v,hv,hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    (hne.image L) hK.isComplete hcK (L x)
  obtain ⟨p,hp,rfl⟩ := hv
  refine ⟨p,hp,?_⟩
  intro z hz
  have hi := (norm_eq_iInf_iff_real_inner_le_zero hcK ⟨p,hp,rfl⟩).mp hmin
    (L z) ⟨z,hz,rfl⟩
  rw [dot_inner]
  simpa [L,← map_sub] using hi

/-- On every nonzero ray from the unit ball, choose a point on the outer square. -/
theorem ray_outer_square (p u : Space) (hp : ‖p‖ ≤ 1) (hu : u ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ ‖p+a • u‖ = 3 ∧ 2 ≤ a*euclid u := by
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let b := 5/‖u‖
  have hb : 0 < b := div_pos (by norm_num) hn
  have hbu : ‖b • u‖ = 5 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hb]
    dsimp [b]
    field_simp
  have hend : 3 ≤ ‖p+b • u‖ := by
    have htri := norm_sub_le (p+b • u) p
    have he : p+b • u-p = b • u := by abel
    rw [he,hbu] at htri
    linarith only [htri,hp]
  have hcont : Continuous (fun a : ℝ => ‖p+a • u‖) := by fun_prop
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc hb.le hcont.continuousOn
    (show 3 ∈ Icc ‖p+(0 : ℝ) • u‖ ‖p+b • u‖ from
      ⟨by simpa using (hp.trans (by norm_num : (1 : ℝ) ≤ 3)),hend⟩)
  change ‖p+a • u‖ = 3 at he
  have ha0 : 0 < a := by
    by_contra h
    have haz : a = 0 := le_antisymm (le_of_not_gt h) ha.1
    subst a
    simp only [zero_smul,add_zero] at he
    linarith only [he,hp]
  refine ⟨a,ha0,he,?_⟩
  have ht := norm_add_le p (a • u)
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos ha0] at ht
  have huE := mul_le_mul_of_nonneg_left (norm_le_euclid u) ha0.le
  linarith only [ht,hp,huE]

theorem dot_add_left (x y z : Space) : dot (x+y) z=dot x z+dot y z := by
  simp [dot,add_mul,Finset.sum_add_distrib]
theorem dot_add_right (x y z : Space) : dot x (y+z)=dot x y+dot x z := by
  simp [dot,mul_add,Finset.sum_add_distrib]
theorem dot_sub_left (x y z : Space) : dot (x-y) z=dot x z-dot y z := by
  simp [dot,sub_mul,Finset.sum_sub_distrib]
theorem dot_sub_right (x y z : Space) : dot x (y-z)=dot x y-dot x z := by
  simp [dot,mul_sub,Finset.sum_sub_distrib]
theorem dot_smul_left (a : ℝ) (x y : Space) : dot (a • x) y=a*dot x y := by
  simp [dot,Finset.mul_sum,mul_assoc]
theorem dot_smul_right (a : ℝ) (x y : Space) : dot x (a • y)=a*dot x y := by
  simp [dot,Finset.mul_sum,mul_left_comm]
theorem dot_comm (x y : Space) : dot x y=dot y x := by
  simp [dot,mul_comm]
theorem dot_self (x : Space) : dot x x=euclid x^2 := by
  rw [euclid_sq]
  simp [dot,pow_two]

/-- Dimension-independent nearest-support estimate, with additive slack. -/
theorem support_error_with_slack (a δ τ : ℝ) (u e d : Space)
    (ha : 0 ≤ a) (hδ1 : δ ≤ 1)
    (hfar : 2 ≤ a*euclid u) (he : euclid e ≤ δ)
    (hp : dot u d ≤ 0) (hq : dot (a • u+e-d) (u-d) ≤ τ) :
    euclid u ≤ δ^2/4+τ := by
  have hρ := euclid_nonneg u
  have hη := euclid_nonneg e
  have hcross := (abs_le.mp (abs_dot_le e u)).1
  have hcross' := mul_le_mul_of_nonneg_right he hρ
  have heSq' := mul_self_le_mul_self hη he
  have hfar' := mul_le_mul_of_nonneg_right hfar hρ
  have hsmall := mul_le_mul_of_nonneg_right hδ1 hρ
  have hsign := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a+1 by linarith) hp
  have hcomplete : -(euclid e^2)/4 ≤ dot d d-dot e d := by
    have hh : 0 ≤ dot (d-(1/2 : ℝ) • e) (d-(1/2 : ℝ) • e) := by
      rw [dot_self]
      positivity
    simp only [dot_sub_left,dot_sub_right,dot_smul_left,dot_smul_right] at hh
    rw [dot_comm d e,dot_self e] at hh
    nlinarith only [hh]
  have hid : dot (a • u+e-d) (u-d) =
      a*euclid u^2+dot e u-(a+1)*dot u d+dot d d-dot e d := by
    simp only [dot_sub_left,dot_sub_right,dot_add_left,dot_smul_left]
    rw [dot_comm d u,dot_self u]
    ring
  rw [hid] at hq
  nlinarith only [hcross,hcross',heSq',hfar',hsmall,hsign,hcomplete,hq]

end DiscreteEntropy.Approximation.FullBase
