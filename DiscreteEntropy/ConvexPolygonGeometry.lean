/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.QuantitativeConvexFrontier
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Geometry for a quadratic-accuracy polygonal approximation.
The target is any nonempty compact convex subset of the unit square.
This module does not assume entropy membership from an outer approximation. -/
noncomputable section
open Set Metric
namespace DiscreteEntropy.Approximation.Polygon

def dot (x y : Plane) : ℝ := x 0*y 0+x 1*y 1
def euclid (x : Plane) : ℝ := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 2))‖

theorem dot_inner (x y : Plane) : dot x y =
    inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 y) := by
  simp [dot,EuclideanSpace.inner_toLp_toLp,dotProduct,Fin.sum_univ_two,mul_comm]

theorem euclid_nonneg (x : Plane) : 0 ≤ euclid x := norm_nonneg _

theorem euclid_sq (x : Plane) : euclid x^2 = x 0^2+x 1^2 := by
  simpa [euclid,Fin.sum_univ_two] using
    (EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 2)))

theorem abs_dot_le (x y : Plane) : |dot x y| ≤ euclid x*euclid y := by
  rw [dot_inner]
  exact abs_real_inner_le_norm _ _

theorem norm_le_euclid (x : Plane) : ‖x‖ ≤ euclid x := by
  apply (pi_norm_le_iff_of_nonneg (euclid_nonneg x)).mpr
  intro i
  exact PiLp.norm_apply_le (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 2)) i

theorem euclid_smul (a : ℝ) (x : Plane) : euclid (a • x) = |a| * euclid x := by
  simp [euclid,WithLp.toLp_smul,norm_smul,Real.norm_eq_abs]

/-- A genuine nearest point supplies the supporting half-space inequality. -/
theorem exists_support (S : Set Plane) (hS : IsCompact S) (hne : S.Nonempty)
    (hc : Convex ℝ S) (x : Plane) :
    ∃ p ∈ S, ∀ z ∈ S, dot (x-p) (z-p) ≤ 0 := by
  let L : Plane ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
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
theorem ray_outer_square (p u : Plane) (hp : ‖p‖ ≤ 1) (hu : u ≠ 0) :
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

/-- The supporting plane at a nearby outer-grid point misses the true
projection direction by at most a quadratic error. -/
theorem support_error (a δ : ℝ) (u e d : Plane)
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hfar : 2 ≤ a*euclid u) (he : euclid e ≤ δ)
    (hp : dot u d ≤ 0) (hq : dot (a • u+e-d) (u-d) ≤ 0) :
    euclid u ≤ δ^2/4 := by
  have hρ := euclid_nonneg u
  have hη := euclid_nonneg e
  have heSq := euclid_sq e
  have hcross := (abs_le.mp (abs_dot_le e u)).1
  have hcross' := mul_le_mul_of_nonneg_right he hρ
  have heSq' := mul_self_le_mul_self hη he
  have hfar' := mul_le_mul_of_nonneg_right hfar hρ
  have hsmall := mul_le_mul_of_nonneg_right hδ1 hρ
  have hsign := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a+1 by linarith) hp
  have hcomplete : -(euclid e^2)/4 ≤ dot d d-dot e d := by
    have h0 := sq_nonneg (d 0-e 0/2)
    have h1 := sq_nonneg (d 1-e 1/2)
    simp only [dot]
    nlinarith only [heSq,h0,h1]
  have hid : dot (a • u+e-d) (u-d) =
      a*euclid u^2+dot e u-(a+1)*dot u d+dot d d-dot e d := by
    rw [euclid_sq]
    simp only [dot,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hid] at hq
  nlinarith only [hcross,hcross',heSq',hfar',hsmall,hsign,hcomplete,hq]

end DiscreteEntropy.Approximation.Polygon
