/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.PolynomialTarskiComputation

/-! Separate tail signs from root/critical-point queries. This removes the
Cauchy-bound endpoint factors from the coefficient criterion for projection. -/
namespace SPLP.RealElimination
noncomputable section
open Set Polynomial Filter
open scoped Classical
variable {ι : Type*} [Fintype ι]

def positiveTail (p : ℝ[X]) : SignType := SignType.sign p.leadingCoeff

def negativeTail (p : ℝ[X]) : SignType := positiveTail (p.comp (-X))

theorem eventually_positiveTail (p : ℝ[X]) :
    ∀ᶠ x : ℝ in atTop, SignType.sign (p.eval x) = positiveTail p := by
  by_cases hp : p = 0
  · subst p
    simp [positiveTail]
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hp) with hneg | hpos
  · have ht : ∀ᶠ x : ℝ in atTop, p.leadingCoeff * x ^ p.natDegree < 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact mul_neg_of_neg_of_pos hneg (pow_pos hx _)
    filter_upwards [p.isEquivalent_atTop_lead.eventually_neg ht] with x hx
    simp [positiveTail, sign_neg hx, sign_neg hneg]
  · have ht : ∀ᶠ x : ℝ in atTop, 0 < p.leadingCoeff * x ^ p.natDegree := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact mul_pos hpos (pow_pos hx _)
    filter_upwards [p.isEquivalent_atTop_lead.eventually_pos ht] with x hx
    simp [positiveTail, sign_pos hx, sign_pos hpos]

theorem eventually_negativeTail (p : ℝ[X]) :
    ∀ᶠ x : ℝ in atBot, SignType.sign (p.eval x) = negativeTail p := by
  have h := tendsto_neg_atBot_atTop.eventually (eventually_positiveTail (p.comp (-X)))
  simpa only [eval_comp, eval_neg, eval_X, neg_neg, negativeTail] using h

theorem positiveTail_realized (p : ι → ℝ[X]) :
    ∃ x : ℝ, ∀ i, SignType.sign ((p i).eval x) = positiveTail (p i) :=
  (eventually_all.mpr (fun i => eventually_positiveTail (p i))).exists

theorem negativeTail_realized (p : ι → ℝ[X]) :
    ∃ x : ℝ, ∀ i, SignType.sign ((p i).eval x) = negativeTail (p i) :=
  (eventually_all.mpr (fun i => eventually_negativeTail (p i))).exists

/-- Only actual roots and critical points; no coefficient root bound. -/
def criticalPolynomial (p : ℝ[X]) : ℝ[X] :=
  p * (if p.derivative = 0 then 1 else p.derivative)

theorem criticalPolynomial_ne_zero {p : ℝ[X]} (hp : p ≠ 0) :
    criticalPolynomial p ≠ 0 := by
  apply mul_ne_zero hp
  split_ifs with hd
  · exact one_ne_zero
  · exact hd

theorem root_criticalPolynomial {p : ℝ[X]} {x : ℝ} (hx : p.eval x = 0) :
    (criticalPolynomial p).eval x = 0 := by
  simp only [criticalPolynomial, eval_mul, hx, zero_mul]

theorem derivative_root_criticalPolynomial {p : ℝ[X]} (hp : p.derivative ≠ 0)
    {x : ℝ} (hx : p.derivative.eval x = 0) : (criticalPolynomial p).eval x = 0 := by
  simp only [criticalPolynomial, if_neg hp, eval_mul, hx, mul_zero]

/-- The sign vector at every point is a tail vector or occurs at an actual
root/critical point. No finite tail bound appears in the conclusion. -/
theorem signs_tail_or_critical (p : ι → ℝ[X]) (x : ℝ) :
    (∀ i, SignType.sign ((p i).eval x) = positiveTail (p i)) ∨
    (∀ i, SignType.sign ((p i).eval x) = negativeTail (p i)) ∨
    ∃ y : ℝ, (criticalPolynomial (familyProduct p)).eval y = 0 ∧
      ∀ i, SignType.sign ((p i).eval y) = SignType.sign ((p i).eval x) := by
  let F := familyProduct p
  have hF : F ≠ 0 := familyProduct_ne_zero p
  by_cases hx : F.eval x = 0
  · exact Or.inr (Or.inr ⟨x, root_criticalPolynomial hx, fun _ => rfl⟩)
  by_cases hleft : ∃ a, F.eval a = 0 ∧ a < x
  · by_cases hright : ∃ b, F.eval b = 0 ∧ x < b
    · obtain ⟨a, b, ha, hb, hax, hxb, hgap⟩ := surrounding_roots hF hx hleft hright
      obtain ⟨y, hy, hdy⟩ := exists_deriv_eq_zero (hax.trans hxb) F.continuousOn (ha.trans hb.symm)
      have hd : F.derivative.eval y = 0 := by rwa [← F.deriv]
      exact Or.inr (Or.inr ⟨y,
        derivative_root_criticalPolynomial (derivative_ne_zero_of_root hF ha) hd,
        family_signs_constant_on isPreconnected_Ioo p hgap hy ⟨hax, hxb⟩⟩)
    · have hfree : ∀ t ∈ Ici x, F.eval t ≠ 0 := by
        intro t ht hz
        change x ≤ t at ht
        rcases eq_or_lt_of_le ht with rfl | hxt
        · exact hx hz
        · exact hright ⟨t, hz, hxt⟩
      obtain ⟨y, hy, hsign⟩ := ((eventually_ge_atTop x).and
        (eventually_all.mpr (fun i => eventually_positiveTail (p i)))).exists
      exact Or.inl (fun i =>
        (family_signs_constant_on isPreconnected_Ici p hfree (le_refl x) hy i).trans (hsign i))
  · have hfree : ∀ t ∈ Iic x, F.eval t ≠ 0 := by
      intro t ht hz
      change t ≤ x at ht
      rcases lt_or_eq_of_le ht with htx | rfl
      · exact hleft ⟨t, hz, htx⟩
      · exact hx hz
    obtain ⟨y, hy, hsign⟩ := ((eventually_le_atBot x).and
      (eventually_all.mpr (fun i => eventually_negativeTail (p i)))).exists
    exact Or.inr (Or.inl (fun i =>
      (family_signs_constant_on isPreconnected_Iic p hfree (le_refl x) hy i).trans (hsign i)))

theorem exists_sign_condition_iff_tails_roots (p : ι → ℝ[X]) (Φ : (ι → SignType) → Prop) :
    (∃ x : ℝ, Φ (fun i => SignType.sign ((p i).eval x))) ↔
      Φ (fun i => positiveTail (p i)) ∨ Φ (fun i => negativeTail (p i)) ∨
      ∃ y : ℝ, (criticalPolynomial (familyProduct p)).eval y = 0 ∧
        Φ (fun i => SignType.sign ((p i).eval y)) := by
  constructor
  · rintro ⟨x, hΦ⟩
    rcases signs_tail_or_critical p x with hpos | hneg | ⟨y, hy, hsign⟩
    · exact Or.inl ((congrArg Φ (funext hpos)).mp hΦ)
    · exact Or.inr (Or.inl ((congrArg Φ (funext hneg)).mp hΦ))
    · exact Or.inr (Or.inr ⟨y, hy, (congrArg Φ (funext hsign)).mpr hΦ⟩)
  · rintro (hpos | hneg | ⟨y, _, hΦ⟩)
    · obtain ⟨x, hx⟩ := positiveTail_realized p
      exact ⟨x, (congrArg Φ (funext hx)).mpr hpos⟩
    · obtain ⟨x, hx⟩ := negativeTail_realized p
      exact ⟨x, (congrArg Φ (funext hx)).mpr hneg⟩
    · exact ⟨y, hΦ⟩

end
end SPLP.RealElimination
