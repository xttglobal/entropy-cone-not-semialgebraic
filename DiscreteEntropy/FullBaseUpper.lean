/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.FullBasePolynomial
import DiscreteEntropy.FullEntropyProjection

/-! A literal single-polynomial outer approximation of the entire
joint-entropy-one base in fifteen coordinates. -/
noncomputable section
set_option maxHeartbeats 1000000
open scoped BigOperators Classical
open Set Metric MvPolynomial
namespace DiscreteEntropy.Approximation.FullBase

/-- One literal polynomial suffices at degree O(q log q), with error 1/q².
The approximant is compact and contains S; convexity of the approximant
is not asserted. Coefficients depend on supporting points of S. -/
theorem convex_base_single_polynomial (S : Set Space) (hS : IsCompact S)
    (hne : S.Nonempty) (hc : Convex ℝ S) (hnorm : ∀ z ∈ S, ‖z‖ ≤ 1)
    (q : ℕ) (hq : 1 ≤ q) :
    ∃ P : MvPolynomial (Fin 15) ℝ, P.totalDegree ≤ degreeBudget q ∧
      IsCompact {x : Space | eval x P ≤ 0} ∧ {x : Space | eval x P ≤ 0}.Nonempty ∧
      S ⊆ {x : Space | eval x P ≤ 0} ∧
      hausdorffDist {x : Space | eval x P ≤ 0} S ≤ ((q : ℝ)⁻¹)^2 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let δ : ℝ := (q : ℝ)⁻¹
  have hδ : 0 < δ := inv_pos.mpr hqR
  have hδ1 : δ ≤ 1 := (inv_le_one₀ hqR).mpr hq1
  choose p hp hs using (fun i : GridIndex q => exists_support S hS hne hc (gridPoint q i))
  let v : GridIndex q → Space := fun i => gridPoint q i-p i
  let P := sumPoly (Chebyshev.rise (2*q)+Chebyshev.height (Fintype.card (GridIndex q))) v p
  let E : Set Space := {x | eval x P ≤ 0}
  have hsub : S ⊆ E := by
    intro x hx
    apply sum_nonpos_of_support
    intro i
    exact ⟨support_lower _ _ _ (grid_coord_bound q hq i) (hnorm _ (hp i)) (hnorm x hx),hs i x hx⟩
  have hnear (x : Space) (hx : x ∈ E) : ∃ z ∈ S, dist x z ≤ δ^2 := by
    obtain ⟨z,hz,hzsupport⟩ := exists_support S hS hne hc x
    refine ⟨z,hz,?_⟩
    by_cases hzero : x-z=0
    · have hxz : x=z := sub_eq_zero.mp hzero
      simp only [hxz,dist_self]
      exact sq_nonneg δ
    obtain ⟨a,ha,houter,hfar⟩ := ray_outer_square z (x-z) (hnorm z hz) hzero
    obtain ⟨i,hi⟩ := grid_near q hq (z+a • (x-z)) houter.le
    have hsign : dot (x-z) (p i-z) ≤ 0 := hzsupport (p i) (hp i)
    have hslack := support_of_sum_nonpos q hq v p x hx i
    have he : 128*(64*(2*(q : ℝ))^2)⁻¹=δ^2/2 := by
      dsimp [δ]
      field_simp
      ring
    rw [he] at hslack
    have hid₁ : a • (x-z)+(gridPoint q i-(z+a • (x-z)))-(p i-z)=gridPoint q i-p i := by abel
    have hid₂ : x-z-(p i-z)=x-p i := by abel
    have hsupport : dot
        (a • (x-z)+(gridPoint q i-(z+a • (x-z)))-(p i-z)) (x-z-(p i-z)) ≤ δ^2/2 := by
      rw [hid₁,hid₂]
      exact hslack
    have hb := support_error_with_slack a δ (δ^2/2) (x-z)
      (gridPoint q i-(z+a • (x-z))) (p i-z) ha.le hδ1 hfar hi hsign hsupport
    calc
      dist x z = ‖x-z‖ := dist_eq_norm _ _
      _ ≤ euclid (x-z) := norm_le_euclid _
      _ ≤ δ^2 := by nlinarith only [hb,sq_nonneg δ]
  have hclosed : IsClosed E := isClosed_le (MvPolynomial.continuous_eval P) continuous_const
  have hcompact : IsCompact E := by
    apply (isCompact_closedBall (0 : Space) 2).of_isClosed_subset hclosed
    intro x hx
    obtain ⟨z,hz,hd⟩ := hnear x hx
    have htri : ‖x‖ ≤ dist x z+‖z‖ := by
      simpa only [dist_eq_norm,sub_add_cancel] using norm_add_le (x-z) z
    have hz1 := hnorm z hz
    have hsq : δ^2 ≤ 1 := pow_le_one₀ hδ.le hδ1
    rw [mem_closedBall,dist_zero_right]
    linarith only [htri,hd,hz1,hsq]
  refine ⟨P,?_,hcompact,hne.mono hsub,hsub,?_⟩
  · apply (sum_degree (Chebyshev.rise (2*q)+Chebyshev.height (Fintype.card (GridIndex q))) v p).trans
    rw [grid_card]
    exact combined_degree q hq
  · apply hausdorffDist_le_of_mem_dist (sq_nonneg δ)
    · exact hnear
    · intro z hz
      exact ⟨z,hsub hz,by simp only [dist_self]; exact sq_nonneg δ⟩

theorem full_base_single_polynomial_upper (q : ℕ) (hq : 1 ≤ q) :
    ∃ P : MvPolynomial (Fin 15) ℝ, P.totalDegree ≤ degreeBudget q ∧
      IsCompact {x : Space | eval x P ≤ 0} ∧ {x : Space | eval x P ≤ 0}.Nonempty ∧
      GMMCone.fullNormalized ⊆ {x : Space | eval x P ≤ 0} ∧
      hausdorffDist {x : Space | eval x P ≤ 0} GMMCone.fullNormalized ≤ ((q : ℝ)⁻¹)^2 := by
  have hne : GMMCone.fullNormalized.Nonempty := by
    obtain ⟨z,h,hh,hz⟩ := GMMCone.fullProjection_nonempty
    exact ⟨h,hh⟩
  apply convex_base_single_polynomial GMMCone.fullNormalized GMMCone.isCompact_fullNormalized
    hne GMMCone.convex_fullNormalized _ q hq
  intro h hh
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  have ht := GMMCone.entropy_bounds hh.1 (coordinate15Equiv.symm i).val
  have hb : 0 ≤ h i ∧ h i ≤ 1 := by
    simpa [entropyCoordinate_apply,decode15,extend15,
      (coordinate15Equiv.symm i).property,hh.2] using ht
  simpa [Real.norm_eq_abs,abs_of_nonneg hb.1] using hb.2

end DiscreteEntropy.Approximation.FullBase
