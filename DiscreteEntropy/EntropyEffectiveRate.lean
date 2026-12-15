/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.PolynomialCoefficientBounds
import DiscreteEntropy.EntropyRateConstants
import DiscreteEntropy.QuantitativeConvexFrontier
import DiscreteEntropy.EntropyApproximation

/-! An explicit format-dependent Hausdorff error floor for the actual
positive normalized entropy projection, uniformly over real coefficients. -/
noncomputable section
open scoped BigOperators
open MvPolynomial Metric Set
namespace DiscreteEntropy.Approximation

theorem effective_polynomial_frontier_value
    (D : ℕ) (P : MvPolynomial (Fin 2) ℝ) (hD : P.totalDegree ≤ D)
    (hc : ∀ q, |P.coeff q| ≤ 1) (hmax : ∃ q ∈ P.support, |P.coeff q| = 1) :
    ∃ z ∈ GMMCone.projection, z ∈ frontier GMMCone.projection ∧
      Rate.threshold D (Rate.count D) ≤ |eval z P| := by
  classical
  obtain ⟨q₀,hq₀,hc₀⟩ := hmax
  obtain ⟨j,hj,hband⟩ := exists_empty_coefficient_band P.support
    (fun q => |P.coeff q|) (Rate.count D) (support_plane_card P D hD)
    q₀ hq₀ hc₀ (Rate.threshold D) (Rate.threshold_antitone D) (Rate.threshold_zero D)
  let s := P.support.filter (fun q => Rate.threshold D j ≤ |P.coeff q|)
  have hs : s ⊆ P.support := Finset.filter_subset _ _
  have hsne : s.Nonempty := ⟨q₀,Finset.mem_filter.mpr
    ⟨hq₀,by rw [hc₀]; exact Rate.threshold_le_one D j⟩⟩
  obtain ⟨m,hm,hmin⟩ := exists_leading_plane_monomial s hsne
  have hmP := hs hm
  have hmc : Rate.threshold D j ≤ |P.coeff m| := (Finset.mem_filter.mp hm).2
  have hmD : m 0+m 1 ≤ D := (support_plane_degree P hmP).trans hD
  let R := Rate.slope D (Rate.scale D j)
  obtain ⟨z,hz,hfront,hbeta,hx,hxy,hy,hsteep⟩ :=
    RSQuantitative.effective_steep_frontier R (Rate.slope_pos D j)
  have hy0 : 0 < z 1 := hx.trans_le hxy
  have hx1 : z 0 ≤ 1 := hxy.trans hy
  have hbetapos := Rate.beta_pos D j
  have hbeta' : Rate.beta D j ≤ z 0 := by
    simpa only [Rate.beta,pow_two,mul_assoc] using hbeta
  have hsum : (∑ q ∈ s.erase m, |P.coeff q|) ≤ (Rate.count D : ℝ) := by
    calc
      _ ≤ ∑ _q ∈ s.erase m, (1 : ℝ) := Finset.sum_le_sum (fun q _ => hc q)
      _ = ((s.erase m).card : ℝ) := by simp
      _ ≤ (P.support.card : ℝ) := by
        exact_mod_cast Finset.card_le_card ((Finset.erase_subset _ _).trans hs)
      _ ≤ (Rate.count D : ℝ) := by exact_mod_cast support_plane_card P D hD
  have hcorr : (∑ q ∈ s.erase m, |P.coeff q|)*
      (1+(Rate.powerConstant D : ℝ))*z 0/z 1 ≤ Rate.threshold D j/4 := by
    apply (div_le_iff₀ hy0).mpr
    have hh : 4*(Rate.count D : ℝ)*(1+(Rate.powerConstant D : ℝ))*z 0 ≤
        Rate.threshold D j*z 1 := by
      calc
        _ = ((R : ℝ)*Rate.threshold D j)*z 0 := by rw [Rate.slope_identity]
        _ = Rate.threshold D j*((R : ℝ)*z 0) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsteep.le (Rate.threshold_pos D j).le
    have hh' : (∑ q ∈ s.erase m, |P.coeff q|)*(1+(Rate.powerConstant D : ℝ))*z 0 ≤
        (Rate.count D : ℝ)*(1+(Rate.powerConstant D : ℝ))*z 0 := by gcongr
    nlinarith only [hh,hh']
  have hleading := leading_evaluation_lower s P.coeff m hm hmin (z 0) (z 1)
    (Rate.powerConstant D) hx hxy hy
    (Rate.uniform_power_upper D (m 0) (by omega) z hz hx)
  have hmon : Rate.beta D j^D ≤ z 0^m 0*z 1^m 1 := by
    calc
      _ ≤ z 0^D := by gcongr
      _ ≤ z 0^(m 0+m 1) := pow_le_pow_of_le_one hx.le hx1 hmD
      _ = z 0^m 0*z 0^m 1 := pow_add _ _ _
      _ ≤ _ := by gcongr
  have hhalf : Rate.threshold D j/2*(z 0^m 0*z 1^m 1) ≤
      |∑ q ∈ s, P.coeff q*(z 0^q 0*z 1^q 1)| := by
    apply le_trans _ hleading
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have ht := (Rate.threshold_pos D j).le
    linarith only [hmc,hcorr,ht]
  have hstep := Rate.threshold_step D j
  have hQ : 4*(Rate.count D : ℝ)*Rate.threshold D (j+1) ≤
      |∑ q ∈ s, P.coeff q*(z 0^q 0*z 1^q 1)| := by
    calc
      _ = Rate.threshold D j/2*Rate.beta D j^D := by linarith only [hstep]
      _ ≤ Rate.threshold D j/2*(z 0^m 0*z 1^m 1) := by
        exact mul_le_mul_of_nonneg_left hmon (by have := Rate.threshold_pos D j; positivity)
      _ ≤ _ := hhalf
  have hrest : |eval z P-(∑ q ∈ s, P.coeff q*(z 0^q 0*z 1^q 1))| ≤
      (Rate.count D : ℝ)*Rate.threshold D (j+1) := by
    rw [plane_eval_sum,← Finset.sum_sdiff hs,add_sub_cancel_right]
    calc
      _ ≤ ∑ q ∈ P.support \ s, |P.coeff q*(z 0^q 0*z 1^q 1)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ P.support \ s, Rate.threshold D (j+1) := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨hqP,hqs⟩ := Finset.mem_sdiff.mp hq
        have hsmall : |P.coeff q| < Rate.threshold D j := by
          by_contra hn
          exact hqs (Finset.mem_filter.mpr ⟨hqP,le_of_not_gt hn⟩)
        have hnext := (hband q hqP hsmall).le
        have hmon0 : 0 ≤ z 0^q 0*z 1^q 1 := by positivity
        have hmon1 : z 0^q 0*z 1^q 1 ≤ (1 : ℝ) := by
          exact mul_le_one₀ (pow_le_one₀ hx.le hx1)
            (pow_nonneg hy0.le _) (pow_le_one₀ hy0.le hy)
        rw [abs_mul,abs_of_nonneg hmon0]
        simpa only [mul_one] using mul_le_mul hnext hmon1 hmon0 (Rate.threshold_pos D (j+1)).le
      _ = ((P.support \ s).card : ℝ)*Rate.threshold D (j+1) := by simp
      _ ≤ (Rate.count D : ℝ)*Rate.threshold D (j+1) := by
        apply mul_le_mul_of_nonneg_right _ (Rate.threshold_pos D (j+1)).le
        exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans (support_plane_card P D hD)
  have htri : |∑ q ∈ s, P.coeff q*(z 0^q 0*z 1^q 1)| ≤
      |eval z P|+|eval z P-(∑ q ∈ s, P.coeff q*(z 0^q 0*z 1^q 1))| := by
    calc
      _ = |eval z P-(eval z P-(∑ q ∈ s, P.coeff q*(z 0^q 0*z 1^q 1)))| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  have hN : (1 : ℝ) ≤ Rate.count D := by exact_mod_cast Rate.count_pos D
  have hnext : Rate.threshold D (j+1) ≤ |eval z P| := by
    have hh := mul_le_mul_of_nonneg_right hN (Rate.threshold_pos D (j+1)).le
    have ht := (Rate.threshold_pos D (j+1)).le
    nlinarith only [hQ,hrest,htri,hh,ht]
  exact ⟨z,hz,hfront,(Rate.threshold_antitone D (by omega : j+1 ≤ Rate.count D)).trans hnext⟩

/-- Explicit numerical error floor for bounded-degree frontier equations. -/
theorem effective_frontier_degree_gap (D : ℕ) (hD : 1 ≤ D)
    (E : Set Plane) (hE : IsCompact E) (he : E.Nonempty)
    (hcert : ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ D ∧
      ∀ z ∈ frontier E, eval z P = 0) :
    Rate.accuracy D ≤ hausdorffDist E GMMCone.projection := by
  by_contra hn
  have hn' := lt_of_not_ge hn
  obtain ⟨P,hP,hPD,hvanish⟩ := hcert
  obtain ⟨Q,hQP,hcoeff,hmax,hzero⟩ := exists_coefficient_normalization P hP
  have hQD := hQP.trans hPD
  obtain ⟨z,hz,hfront,hvalue⟩ := effective_polynomial_frontier_value D Q hQD hcoeff hmax
  have hclose := close_of_hausdorff_lt hE GMMCone.isCompact_projection he projection_nonempty hn'
  obtain ⟨w,hw,hdist⟩ := frontier_near_of_close GMMCone.isCompact_projection.isClosed
    GMMCone.convex_projection hE.isClosed (Rate.accuracy_pos D hD) hclose hfront
  have hzabs : ∀ i, |z i| ≤ 1 := by
    have hb := GMMCone.box_bounds hz
    intro i
    fin_cases i
    · change |z 0| ≤ 1
      rw [abs_of_nonneg hb.1]
      exact hb.2.1
    · change |z 1| ≤ 1
      rw [abs_of_nonneg hb.2.2.1]
      exact hb.2.2.2
  have hwabs : ∀ i, |w i| ≤ 2 := by
    intro i
    have hc : |w i-z i| ≤ dist w z := by simpa only [Real.dist_eq] using dist_le_pi_dist w z i
    have hh := abs_sub_abs_le_abs_sub (w i) (z i)
    have hi := hzabs i
    have hsmall := Rate.accuracy_small D hD
    linarith only [hc,hh,hi,hdist,hsmall]
  have hwzero : eval w Q = 0 := hzero w (hvanish w hw)
  have hLip := normalized_polynomial_lipschitz Q D hQD hcoeff z w
    (fun i => (hzabs i).trans (by norm_num)) hwabs
  rw [hwzero,sub_zero] at hLip
  have hLip' : |eval z Q| ≤ (Rate.lip D : ℝ)*dist z w := by
    simpa only [Rate.lip,Rate.count,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hLip
  have hLpos : (0 : ℝ) < Rate.lip D := by exact_mod_cast Rate.lip_pos D hD
  have hnear := mul_lt_mul_of_pos_left (show dist z w < 6*Rate.accuracy D by
    simpa only [dist_comm] using hdist) hLpos
  have hid := Rate.accuracy_identity D hD
  have ht := Rate.threshold_pos D (Rate.count D)
  nlinarith only [hvalue,hLip',hnear,hid,ht]

/-- The number of real polynomials and their degrees give a computable
positive floor, with arbitrary coefficients and arbitrary finite Boolean syntax. -/
theorem effective_format_entropy_gap (s d : ℕ) (E : Set Plane)
    (hE : IsCompact E) (he : E.Nonempty) (hf : HasFormat s d E) :
    Rate.accuracy (max 1 (s*d)) ≤ hausdorffDist E GMMCone.projection := by
  obtain ⟨P,hP,hD,hzero⟩ := hf.frontier_polynomial
  exact effective_frontier_degree_gap (max 1 (s*d)) (le_max_left _ _) E hE he
    ⟨P,hP,hD.trans (le_max_right _ _),hzero⟩

end DiscreteEntropy.Approximation
