/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.PolynomialSignCells

namespace SPLP.RealElimination
noncomputable section
open scoped Classical
open Set Polynomial
variable {ι : Type*} [Fintype ι]

/-- The sample set has finitely many actual roots and two explicit
coefficient bounds. It remains finite when p or its derivative is zero. -/
def samplePoints (p : ℝ[X]) : Finset ℝ :=
  p.roots.toFinset ∪ p.derivative.roots.toFinset ∪ {-rootRadius p, rootRadius p}

theorem root_mem_samplePoints {p : ℝ[X]} (hp : p ≠ 0) {x : ℝ} (hx : p.eval x = 0) :
    x ∈ samplePoints p := by
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
    (Or.inl (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hx)))))

theorem derivative_root_mem_samplePoints {p : ℝ[X]} (hp : p.derivative ≠ 0)
    {x : ℝ} (hx : p.derivative.eval x = 0) : x ∈ samplePoints p := by
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
    (Or.inr (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hx)))))

theorem left_radius_mem_samplePoints (p : ℝ[X]) : -rootRadius p ∈ samplePoints p := by
  exact Finset.mem_union.mpr (Or.inr (by simp))

theorem right_radius_mem_samplePoints (p : ℝ[X]) : rootRadius p ∈ samplePoints p := by
  exact Finset.mem_union.mpr (Or.inr (by simp))

/-- Every sign vector of an arbitrary finite real polynomial family is
realized at one of finitely many root/critical-point/tail samples.
Zero polynomials, constants, repeated roots and empty families are included. -/
theorem exists_sample_same_signs (p : ι → ℝ[X]) (x : ℝ) :
    ∃ y ∈ samplePoints (familyProduct p),
      ∀ i, SignType.sign ((p i).eval y) = SignType.sign ((p i).eval x) := by
  let F := familyProduct p
  have hF : F ≠ 0 := familyProduct_ne_zero p
  by_cases hx : F.eval x = 0
  · exact ⟨x, root_mem_samplePoints hF hx, fun _ => rfl⟩
  by_cases hleft : ∃ a, F.eval a = 0 ∧ a < x
  · by_cases hright : ∃ b, F.eval b = 0 ∧ x < b
    · obtain ⟨a, b, ha, hb, hax, hxb, hgap⟩ := surrounding_roots hF hx hleft hright
      obtain ⟨y, hy, hdy⟩ := exists_deriv_eq_zero (hax.trans hxb) F.continuousOn (ha.trans hb.symm)
      have hroot : F.derivative.eval y = 0 := by rwa [← F.deriv]
      refine ⟨y, derivative_root_mem_samplePoints (derivative_ne_zero_of_root hF ha) hroot, ?_⟩
      exact family_signs_constant_on isPreconnected_Ioo p hgap hy ⟨hax, hxb⟩
    · let C := Ici (min x (rootRadius F))
      have hfree : ∀ t ∈ C, F.eval t ≠ 0 := by
        intro t ht hroot
        have htx : t < x := by
          rcases lt_trichotomy t x with h | rfl | h
          · exact h
          · exact (hx hroot).elim
          · exact (hright ⟨t, hroot, h⟩).elim
        have htR := (root_between_radius hF hroot).2
        exact (not_le_of_gt (lt_min htx htR)) ht
      refine ⟨rootRadius F, right_radius_mem_samplePoints F, ?_⟩
      exact family_signs_constant_on isPreconnected_Ici p hfree
        (min_le_right x (rootRadius F)) (min_le_left x (rootRadius F))
  · let C := Iic (max x (-rootRadius F))
    have hfree : ∀ t ∈ C, F.eval t ≠ 0 := by
      intro t ht hroot
      have hxt : x < t := by
        rcases lt_trichotomy t x with h | rfl | h
        · exact (hleft ⟨t, hroot, h⟩).elim
        · exact (hx hroot).elim
        · exact h
      have hRt := (root_between_radius hF hroot).1
      exact (not_le_of_gt (max_lt hxt hRt)) ht
    refine ⟨-rootRadius F, left_radius_mem_samplePoints F, ?_⟩
    exact family_signs_constant_on isPreconnected_Iic p hfree
      (le_max_right x (-rootRadius F)) (le_max_left x (-rootRadius F))

/-- This covers every Boolean condition on the input signs, rather than
only conjunctions of strict inequalities or generic simple-root cases. -/
theorem exists_sign_condition_iff_samples (p : ι → ℝ[X]) (Φ : (ι → SignType) → Prop) :
    (∃ x : ℝ, Φ (fun i => SignType.sign ((p i).eval x))) ↔
      ∃ y ∈ samplePoints (familyProduct p), Φ (fun i => SignType.sign ((p i).eval y)) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, hsign⟩ := exists_sample_same_signs p x
    refine ⟨y, hy, ?_⟩
    rw [funext hsign]
    exact hx
  · rintro ⟨y, _, hy⟩
    exact ⟨y, hy⟩

/-- One nonzero polynomial contains every required sample among its roots.
The derivative factor is omitted when it is identically zero. -/
def samplingPolynomial (p : ℝ[X]) : ℝ[X] :=
  (X - C (-rootRadius p)) * (X - C (rootRadius p)) * p *
    (if p.derivative = 0 then 1 else p.derivative)

theorem samplingPolynomial_ne_zero {p : ℝ[X]} (hp : p ≠ 0) : samplingPolynomial p ≠ 0 := by
  unfold samplingPolynomial
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) hp)
  split_ifs with hd
  · exact one_ne_zero
  · exact hd

theorem samplePoints_are_roots {p : ℝ[X]} {x : ℝ} (hx : x ∈ samplePoints p) :
    (samplingPolynomial p).eval x = 0 := by
  rcases Finset.mem_union.mp hx with hroots | htail
  · rcases Finset.mem_union.mp hroots with hp | hd
    · have h : p.eval x = 0 := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hp)
      simp only [samplingPolynomial, eval_mul, h, mul_zero, zero_mul]
    · have hm := Multiset.mem_toFinset.mp hd
      have h : p.derivative.eval x = 0 := isRoot_of_mem_roots hm
      simp only [samplingPolynomial, if_neg (ne_zero_of_mem_roots hm), eval_mul, h, mul_zero]
  · rcases Finset.mem_insert.mp htail with rfl | hx
    · simp only [samplingPolynomial, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
    · have hx' := Finset.mem_singleton.mp hx
      subst x
      simp only [samplingPolynomial, eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero, zero_mul]

/-- Exact reduction of arbitrary Boolean sign feasibility on the real
line to sign feasibility at the roots of one explicitly nonzero polynomial. -/
theorem exists_sign_condition_iff_roots (p : ι → ℝ[X]) (Φ : (ι → SignType) → Prop) :
    (samplingPolynomial (familyProduct p) ≠ 0) ∧
    ((∃ x : ℝ, Φ (fun i => SignType.sign ((p i).eval x))) ↔
      ∃ y : ℝ, (samplingPolynomial (familyProduct p)).eval y = 0 ∧
        Φ (fun i => SignType.sign ((p i).eval y))) := by
  refine ⟨samplingPolynomial_ne_zero (familyProduct_ne_zero p), ?_⟩
  constructor
  · intro h
    obtain ⟨y, hy, hΦ⟩ := (exists_sign_condition_iff_samples p Φ).mp h
    exact ⟨y, samplePoints_are_roots hy, hΦ⟩
  · rintro ⟨y, _, hΦ⟩
    exact ⟨y, hΦ⟩

end
end SPLP.RealElimination
