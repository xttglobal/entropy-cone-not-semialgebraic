/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RationalCriticalFamily

/-! One-variable existential sign feasibility preserves the literal finite
Boolean polynomial sign domain. No projection hypothesis is used. -/
namespace SPLP.RealElimination
noncomputable section
open Set Polynomial
open scoped Classical
variable {ι κ : Type*} [Fintype κ] {C : PolynomialSignDomain ι}

theorem root_sign_feasibility {H : (ι → ℝ) → ℝ[X]} (hH : RationalPolynomial C H)
    (hNZ : ∀ x, H x ≠ 0) (p : κ → (ι → ℝ) → ℝ[X])
    (hp : ∀ i, RationalPolynomial C (p i)) (Φ : (κ → SignType) → Prop) :
    C.holds {x | ∃ y : ℝ, (H x).eval y = 0 ∧ Φ (fun i => SignType.sign ((p i x).eval y))} := by
  let A : (κ → SignType) → Set (ι → ℝ) :=
    fun σ => {x | Φ σ ∧ 0 < patternCount (H x) (fun i => p i x) σ}
  have hA : ∀ σ, C.holds (A σ) := by
    intro σ
    by_cases hΦ : Φ σ
    · simpa only [A, hΦ, true_and, Nat.cast_pos] using (hH.pattern_count p hp σ).positive_set
    · simpa only [A, hΦ, false_and, setOf_false] using C.empty
  have he : {x | ∃ y : ℝ, (H x).eval y = 0 ∧ Φ (fun i => SignType.sign ((p i x).eval y))} =
      ⋃ σ, A σ := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion, A]
    constructor
    · rintro ⟨y, hy, hΦ⟩
      refine ⟨fun i => SignType.sign ((p i x).eval y), hΦ, ?_⟩
      exact (exists_root_pattern_iff_count_pos (hNZ x) (fun i => p i x) _).mp
        ⟨y, hy, fun _ => rfl⟩
    · rintro ⟨σ, hΦ, hc⟩
      obtain ⟨y, hy, hsign⟩ := (exists_root_pattern_iff_count_pos (hNZ x) (fun i => p i x) σ).mpr hc
      exact ⟨y, hy, (congrArg Φ (funext hsign)).mpr hΦ⟩
  exact he.symm ▸ C.iUnion A hA

/-- A genuine one-real-variable elimination theorem for arbitrary finite
sign predicates and uniformly bounded piecewise-rational polynomial
families. The domain assumptions are only finite Boolean polynomial atoms. -/
theorem rational_sign_feasibility (p : κ → (ι → ℝ) → ℝ[X])
    (hp : ∀ i, RationalPolynomial C (p i)) (Φ : (κ → SignType) → Prop) :
    C.holds {x | ∃ y : ℝ, Φ (fun i => SignType.sign ((p i x).eval y))} := by
  have hpos : C.holds {x | Φ (fun i => positiveTail (p i x))} := by
    simpa only [sign_positiveInfinity] using PiecewiseRational.sign_condition
      (fun i x => (Sturm.sgn_pos_inf (p i x) : ℝ)) (fun i => (hp i).positiveInfinity) Φ
  have hneg : C.holds {x | Φ (fun i => negativeTail (p i x))} := by
    simpa only [sign_negativeInfinity] using PiecewiseRational.sign_condition
      (fun i x => (Sturm.sgn_neg_inf (p i x) : ℝ)) (fun i => (hp i).negativeInfinity) Φ
  have hcritical := (RationalPolynomial.nonzero_product p hp).critical_polynomial
  have hroot := root_sign_feasibility hcritical
    (fun x => criticalPolynomial_ne_zero (familyProduct_ne_zero (fun i => p i x))) p hp Φ
  have h := C.union hpos (C.union hneg hroot)
  convert h using 1
  ext x
  simp only [mem_setOf_eq, mem_union]
  exact exists_sign_condition_iff_tails_roots (fun i => p i x) Φ

end
end SPLP.RealElimination
