/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RationalTarskiQueries

namespace SPLP.RealElimination
noncomputable section
open Polynomial Set
open scoped Classical
variable {ι κ : Type*} [Fintype κ] {C : PolynomialSignDomain ι}

theorem familyProduct_eq_ite (p : κ → ℝ[X]) :
    familyProduct p = ∏ i, if p i = 0 then 1 else p i := by
  rw [familyProduct, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hp : p i = 0 <;> simp [hp]

theorem RationalPolynomial.nonzero_product (p : κ → (ι → ℝ) → ℝ[X])
    (hp : ∀ i, RationalPolynomial C (p i)) :
    RationalPolynomial C (fun x => familyProduct (fun i => p i x)) := by
  have hi : ∀ i, RationalPolynomial C (fun x => if p i x = 0 then 1 else p i x) := by
    intro i
    apply (RationalPolynomial.ite {x | p i x = 0} (hp i).zero_set
      (RationalPolynomial.const C 1) (hp i)).congr
    intro x
    by_cases hx : p i x = 0
    · simp only [mem_setOf_eq, if_pos hx]
    · simp only [mem_setOf_eq, if_neg hx]
  have h := RationalPolynomial.prod Finset.univ
    (fun i x => if p i x = 0 then 1 else p i x)
    (fun i _ => hi i)
  apply h.congr
  intro x
  rw [familyProduct_eq_ite]

theorem RationalPolynomial.critical_polynomial {p : (ι → ℝ) → ℝ[X]}
    (hp : RationalPolynomial C p) : RationalPolynomial C (fun x => criticalPolynomial (p x)) := by
  have h := hp.mul (RationalPolynomial.ite {x | (p x).derivative = 0}
    hp.derivative.zero_set (RationalPolynomial.const C 1) hp.derivative)
  apply h.congr
  intro x
  by_cases hx : (p x).derivative = 0
  · simp only [criticalPolynomial, mem_setOf_eq, if_pos hx]
  · simp only [criticalPolynomial, mem_setOf_eq, if_neg hx]

theorem RationalPolynomial.exponent_family (p : κ → (ι → ℝ) → ℝ[X])
    (hp : ∀ i, RationalPolynomial C (p i)) (e : κ → Fin 3) :
    RationalPolynomial C (fun x => exponentPolynomial (fun i => p i x) e) :=
  RationalPolynomial.prod Finset.univ (fun i x => p i x ^ (e i).val)
    (fun i _ => (hp i).pow (e i).val)

/-- Exact natural root-pattern counts, viewed as real functions, inherit
piecewise rationality from the proved Tarski-query selector identity. -/
theorem RationalPolynomial.pattern_count {H : (ι → ℝ) → ℝ[X]}
    (hH : RationalPolynomial C H) (p : κ → (ι → ℝ) → ℝ[X])
    (hp : ∀ i, RationalPolynomial C (p i)) (σ : κ → SignType) :
    PiecewiseRational C (fun x => (patternCount (H x) (fun i => p i x) σ : ℝ)) := by
  have h := PiecewiseRational.sum Finset.univ
    (fun e x => ((∏ i, selectorCoeff (σ i) (e i) : ℚ) : ℝ) *
      (SPLP.RealElimination.tarskiQuery (H x) (exponentPolynomial (fun i => p i x) e) : ℝ))
    (fun e _ => (PiecewiseRational.const C ((∏ i, selectorCoeff (σ i) (e i) : ℚ) : ℝ)).mul
      (hH.tarskiQuery (RationalPolynomial.exponent_family p hp e)))
  apply h.congr
  intro x
  exact_mod_cast (patternCount_eq_queries (H x) (fun i => p i x) σ).symm

theorem sign_sturmSign (x : ℝ) : SignType.sign (Sturm.sgn x : ℝ) = SignType.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [Sturm.sgn, hx, not_lt_of_ge hx.le, ne_of_lt hx]
  · simp [Sturm.sgn]
  · simp [Sturm.sgn, hx]

theorem sign_positiveInfinity (p : ℝ[X]) :
    SignType.sign (Sturm.sgn_pos_inf p : ℝ) = positiveTail p := sign_sturmSign p.leadingCoeff

theorem sign_negativeInfinity (p : ℝ[X]) :
    SignType.sign (Sturm.sgn_neg_inf p : ℝ) = negativeTail p := by
  rw [Sturm.sgn_inf_comp]
  exact sign_positiveInfinity (p.comp (-X))

end
end SPLP.RealElimination
