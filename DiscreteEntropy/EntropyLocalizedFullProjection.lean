/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.EntropyLocalizedComplexity
import DiscreteEntropy.FullEntropyProjection

/-! The stronger floor also holds for the full projection, including
negative deficits. Actual positive boundary witnesses survive unclipping. -/
noncomputable section
open Set Metric MvPolynomial
namespace DiscreteEntropy.Approximation

theorem localized_full_family_polynomial_frontier_value {I : Type*} [Fintype I]
    (s D : ℕ) (hcard : Fintype.card I ≤ s) (P : I → MvPolynomial (Fin 2) ℝ)
    (hD : ∀ i, (P i).totalDegree ≤ D)
    (hmax : ∀ i, ∃ q ∈ (P i).support, |(P i).coeff q| = 1) :
    ∃ z ∈ GMMCone.projection, z ∈ frontier GMMCone.fullProjection ∧
      ∀ i, FactorialRate.margin s D/2 ≤ |eval z (P i)| := by
  obtain ⟨z,hz,hfront,hpos,hvalues⟩ :=
    localized_family_polynomial_frontier_value s D hcard P hD hmax
  exact ⟨z,hz,GMMCone.positive_frontier_full hfront hpos,hvalues⟩

theorem localized_full_atom_frontier_family_gap {I : Type*} [Fintype I]
    (s D : ℕ) (hD : 1 ≤ D) (hcard : Fintype.card I ≤ s)
    (E : Set Plane) (hE : IsCompact E) (he : E.Nonempty)
    (P : I → MvPolynomial (Fin 2) ℝ) (hP : ∀ i, P i ≠ 0)
    (hPD : ∀ i, (P i).totalDegree ≤ D)
    (hcover : ∀ w ∈ frontier E, ∃ i, eval w (P i) = 0) :
    FactorialRate.accuracy s D ≤ hausdorffDist E GMMCone.fullProjection := by
  classical
  by_contra hn
  have hn' := lt_of_not_ge hn
  choose Q hQP hcoeff hmax hzero using
    (fun i => exists_coefficient_normalization (P i) (hP i))
  have hQD (i) := (hQP i).trans (hPD i)
  obtain ⟨z,hz,hfront,hvalue⟩ := localized_full_family_polynomial_frontier_value s D hcard Q hQD hmax
  have hclose := close_of_hausdorff_lt hE GMMCone.isCompact_fullProjection he GMMCone.fullProjection_nonempty hn'
  obtain ⟨w,hw,hdist⟩ := frontier_near_of_close GMMCone.isCompact_fullProjection.isClosed
    GMMCone.convex_fullProjection hE.isClosed (FactorialRate.accuracy_pos s D hD) hclose hfront
  obtain ⟨i,hi⟩ := hcover w hw
  have hzabs : ∀ j, |z j| ≤ 1 := by
    have hb := GMMCone.box_bounds hz
    intro j
    fin_cases j
    · change |z 0| ≤ 1
      rw [abs_of_nonneg hb.1]
      exact hb.2.1
    · change |z 1| ≤ 1
      rw [abs_of_nonneg hb.2.2.1]
      exact hb.2.2.2
  have hwabs : ∀ j, |w j| ≤ 2 := by
    intro j
    have hc : |w j-z j| ≤ dist w z := by simpa only [Real.dist_eq] using dist_le_pi_dist w z j
    have hh := abs_sub_abs_le_abs_sub (w j) (z j)
    have hj := hzabs j
    have hsmall := FactorialRate.accuracy_small s D hD
    linarith only [hc,hh,hj,hdist,hsmall]
  have hwzero : eval w (Q i) = 0 := hzero i w hi
  have hLip := normalized_polynomial_lipschitz (Q i) D (hQD i) (hcoeff i) z w
    (fun j => (hzabs j).trans (by norm_num)) hwabs
  rw [hwzero,sub_zero] at hLip
  have hLip' : |eval z (Q i)| ≤ (Rate.lip D : ℝ)*dist z w := by
    simpa only [Rate.lip,Rate.count,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hLip
  have hLpos : (0 : ℝ) < Rate.lip D := by exact_mod_cast Rate.lip_pos D hD
  have hnear := mul_lt_mul_of_pos_left (show dist z w < 6*FactorialRate.accuracy s D by
    simpa only [dist_comm] using hdist) hLpos
  have hid := FactorialRate.accuracy_identity s D hD
  have ht := FactorialRate.margin_pos s D
  have hv := hvalue i
  nlinarith only [hv,hLip',hnear,hid,ht]

theorem localized_full_atom_format_entropy_gap (s d : ℕ) (E : Set Plane)
    (hE : IsCompact E) (he : E.Nonempty) (hf : HasFormat s d E) :
    FactorialRate.accuracy s (max 1 d) ≤ hausdorffDist E GMMCone.fullProjection := by
  classical
  obtain ⟨f,hf,hcard,hdeg⟩ := hf
  let F := f.atoms.filter (fun P => P ≠ 0)
  let I := {P // P ∈ F}
  have hcount : Fintype.card I ≤ s := by
    simpa only [I,Fintype.card_coe] using (Finset.card_filter_le _ _).trans hcard
  apply localized_full_atom_frontier_family_gap s (max 1 d) (le_max_left _ _) hcount E hE he
    (fun i : I => i.val)
  · intro i
    exact (Finset.mem_filter.mp i.property).2
  · intro i
    exact (hdeg i.val (Finset.mem_filter.mp i.property).1).trans (le_max_right _ _)
  · intro w hw
    obtain ⟨P,hPa,hPn,hval⟩ := f.frontier_atom (by simpa only [hf] using hw)
    exact ⟨⟨P,Finset.mem_filter.mpr ⟨hPa,hPn⟩⟩,hval⟩

theorem localized_full_double_exponential_entropy_gap (s d : ℕ) (E : Set Plane)
    (hE : IsCompact E) (he : E.Nonempty) (hf : HasFormat s d E) :
    Real.exp (-Real.exp (1000*(FactorialRate.rows s (max 1 d) : ℝ)*
      Real.log ((FactorialRate.rows s (max 1 d) : ℝ)+2)))≤
      hausdorffDist E GMMCone.fullProjection :=
  (FactorialRate.double_exponential_floor s (max 1 d) (le_max_left _ _)).trans
    (localized_full_atom_format_entropy_gap s d E hE he hf)

/-- A direct necessary format budget; coefficients and Boolean formulas
are unrestricted, and the target is the actual normalized entropy projection. -/
theorem localized_full_complexity_lower (s d : ℕ) (E : Set Plane)
    (hE : IsCompact E) (he : E.Nonempty) (hf : HasFormat s d E)
    (ε : ℝ) (hε : 0<ε) (hsmall : ε≤Real.exp (-1))
    (hclose : hausdorffDist E GMMCone.fullProjection≤ε) :
    Real.log (Real.log ε⁻¹)≤1000*(FactorialRate.rows s (max 1 d) : ℝ)*
      Real.log ((FactorialRate.rows s (max 1 d) : ℝ)+2) := by
  have hlo := (localized_full_double_exponential_entropy_gap s d E hE he hf).trans hclose
  have hloglo := Real.log_le_log (Real.exp_pos _) hlo
  rw [Real.log_exp] at hloglo
  have hloghi := Real.log_le_log hε hsmall
  rw [Real.log_exp] at hloghi
  have hpos : 0<Real.log ε⁻¹ := by rw [Real.log_inv]; linarith only [hloghi]
  have hu : Real.log ε⁻¹≤Real.exp (1000*(FactorialRate.rows s (max 1 d) : ℝ)*
      Real.log ((FactorialRate.rows s (max 1 d) : ℝ)+2)) := by
    rw [Real.log_inv]; linarith only [hloglo]
  have hh := Real.log_le_log hpos hu
  rwa [Real.log_exp] at hh

end DiscreteEntropy.Approximation

