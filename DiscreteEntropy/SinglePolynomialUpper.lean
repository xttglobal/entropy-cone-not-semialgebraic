/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.PolynomialSupportCompression

/-! Explicit single-polynomial outer approximants for every compact convex
plane target in the unit ball of the maximum norm, including empty interior. -/
noncomputable section
set_option maxHeartbeats 1000000
open scoped BigOperators Classical
open Set Metric MvPolynomial
namespace DiscreteEntropy.Approximation.Chebyshev
open Polygon

theorem grid_coord_bound (q : ℕ) (hq : 1 ≤ q) (i : GridIndex q) (j : Fin 2) :
    |gridPoint q i j| ≤ 3 := by
  obtain ⟨side,k⟩ := i
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hk : (k.val : ℝ) ≤ 6*(q : ℝ) := by exact_mod_cast (show k.val ≤ 6*q by omega)
  have hkn : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
  have ht : -3 ≤ (k.val : ℝ)/(q : ℝ)-3 ∧ (k.val : ℝ)/(q : ℝ)-3 ≤ 3 := by
    have hlo := div_nonneg hkn hqR.le
    have hhi : (k.val : ℝ)/(q : ℝ) ≤ 6 := (div_le_iff₀ hqR).mpr (by linarith)
    constructor <;> linarith
  fin_cases side <;> fin_cases j <;> simp [gridPoint]
  all_goals exact abs_le.mpr ht

theorem support_lower (g p x : Plane)
    (hg : ∀ i, |g i| ≤ 3) (hp : ‖p‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    -16 ≤ dot (g-p) (x-p) := by
  have hp' (i : Fin 2) : |p i| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm p i).trans hp
  have hx' (i : Fin 2) : |x i| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm x i).trans hx
  have ha (i : Fin 2) : |g i-p i| ≤ 4 :=
    (abs_sub (g i) (p i)).trans (by linarith [hg i,hp' i])
  have hb (i : Fin 2) : |x i-p i| ≤ 2 :=
    (abs_sub (x i) (p i)).trans (by linarith [hx' i,hp' i])
  have hc (i : Fin 2) : |(g i-p i)*(x i-p i)| ≤ 8 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (g i-p i),abs_nonneg (x i-p i),ha i,hb i,
      mul_nonneg (by linarith [ha i] : 0 ≤ 4-|g i-p i|)
        (by linarith [hb i] : 0 ≤ 2-|x i-p i|)]
  have h0 := (abs_le.mp (hc 0)).1
  have h1 := (abs_le.mp (hc 1)).1
  simp only [dot,Pi.sub_apply]
  linarith

/-- One literal polynomial suffices at degree O(q log q), with error 1/q².
The approximant is compact and contains S; convexity of the approximant
is not asserted. Coefficients depend on supporting points of S. -/
theorem convex_plane_single_polynomial (S : Set Plane) (hS : IsCompact S)
    (hne : S.Nonempty) (hc : Convex ℝ S) (hnorm : ∀ z ∈ S, ‖z‖ ≤ 1)
    (q : ℕ) (hq : 1 ≤ q) :
    ∃ P : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ degreeBudget q ∧
      IsCompact {x : Plane | eval x P ≤ 0} ∧ {x : Plane | eval x P ≤ 0}.Nonempty ∧
      S ⊆ {x : Plane | eval x P ≤ 0} ∧
      hausdorffDist {x : Plane | eval x P ≤ 0} S ≤ ((q : ℝ)⁻¹)^2 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let δ : ℝ := (q : ℝ)⁻¹
  have hδ : 0 < δ := inv_pos.mpr hqR
  have hδ1 : δ ≤ 1 := (inv_le_one₀ hqR).mpr hq1
  choose p hp hs using (fun i : GridIndex q => exists_support S hS hne hc (gridPoint q i))
  let v : GridIndex q → Plane := fun i => gridPoint q i-p i
  let P := sumPoly (rise q+height (Fintype.card (GridIndex q))) v p
  let E : Set Plane := {x | eval x P ≤ 0}
  have hsub : S ⊆ E := by
    intro x hx
    apply sum_nonpos_of_support
    intro i
    exact ⟨support_lower _ _ _ (grid_coord_bound q hq i) (hnorm _ (hp i)) (hnorm x hx),hs i x hx⟩
  have hnear (x : Plane) (hx : x ∈ E) : ∃ z ∈ S, dist x z ≤ δ^2 := by
    obtain ⟨z,hz,hzsupport⟩ := exists_support S hS hne hc x
    refine ⟨z,hz,?_⟩
    by_cases hzero : x-z=0
    · have hxz : x=z := sub_eq_zero.mp hzero
      simp only [hxz,dist_self]
      exact sq_nonneg δ
    obtain ⟨a,ha,houter,hfar⟩ := ray_outer_square z (x-z) (hnorm z hz) hzero
    obtain ⟨i,hi⟩ := grid_near_boundary q hq (z+a • (x-z)) houter
    have hsign : dot (x-z) (p i-z) ≤ 0 := hzsupport (p i) (hp i)
    have hslack := support_of_sum_nonpos q hq v p x hx i
    have he : 16*(64*(q : ℝ)^2)⁻¹=δ^2/4 := by
      dsimp [δ]
      field_simp
      ring
    rw [he] at hslack
    have hid₁ : a • (x-z)+(gridPoint q i-(z+a • (x-z)))-(p i-z)=gridPoint q i-p i := by abel
    have hid₂ : x-z-(p i-z)=x-p i := by abel
    have hsupport : dot
        (a • (x-z)+(gridPoint q i-(z+a • (x-z)))-(p i-z)) (x-z-(p i-z)) ≤ δ^2/4 := by
      rw [hid₁,hid₂]
      exact hslack
    have hb := support_error_with_slack a δ (δ^2/4) (x-z)
      (gridPoint q i-(z+a • (x-z))) (p i-z) ha.le hδ.le hδ1 hfar hi hsign hsupport
    calc
      dist x z = ‖x-z‖ := dist_eq_norm _ _
      _ ≤ euclid (x-z) := norm_le_euclid _
      _ ≤ δ^2 := by nlinarith only [hb,sq_nonneg δ]
  have hclosed : IsClosed E := isClosed_le (MvPolynomial.continuous_eval P) continuous_const
  have hcompact : IsCompact E := by
    apply (isCompact_closedBall (0 : Plane) 2).of_isClosed_subset hclosed
    intro x hx
    obtain ⟨z,hz,hd⟩ := hnear x hx
    have htri : ‖x‖ ≤ dist x z+‖z‖ := by
      simpa only [dist_eq_norm,sub_add_cancel] using norm_add_le (x-z) z
    have hz1 := hnorm z hz
    have hsq : δ^2 ≤ 1 := pow_le_one₀ hδ.le hδ1
    rw [mem_closedBall,dist_zero_right]
    linarith only [htri,hd,hz1,hsq]
  refine ⟨P,?_,hcompact,hne.mono hsub,hsub,?_⟩
  · apply (sum_degree (rise q+height (Fintype.card (GridIndex q))) v p).trans
    rw [gridIndex_card]
    exact combined_degree q hq
  · apply hausdorffDist_le_of_mem_dist (sq_nonneg δ)
    · exact hnear
    · intro z hz
      exact ⟨z,hsub hz,by simp only [dist_self]; exact sq_nonneg δ⟩

theorem single_polynomial_entropy_upper (q : ℕ) (hq : 1 ≤ q) :
    ∃ P : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ degreeBudget q ∧
      IsCompact {x : Plane | eval x P ≤ 0} ∧ {x : Plane | eval x P ≤ 0}.Nonempty ∧
      GMMCone.projection ⊆ {x : Plane | eval x P ≤ 0} ∧
      hausdorffDist {x : Plane | eval x P ≤ 0} GMMCone.projection ≤ ((q : ℝ)⁻¹)^2 := by
  apply convex_plane_single_polynomial GMMCone.projection GMMCone.isCompact_projection
    projection_nonempty GMMCone.convex_projection _ q hq
  intro z hz
  have hb := GMMCone.box_bounds hz
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · change |z 0| ≤ 1
    rw [abs_of_nonneg hb.1]
    exact hb.2.1
  · change |z 1| ≤ 1
    rw [abs_of_nonneg hb.2.2.1]
    exact hb.2.2.2

end DiscreteEntropy.Approximation.Chebyshev
