/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.PolynomialTarskiQueries
import SPLP.SturmTarski.Theorem

/-! Bridge from literal root-sign queries to the signed remainder algorithm.
The parameter-semialgebraicity of that algorithm is a separate obligation. -/
namespace SPLP.RealElimination
noncomputable section
open Polynomial
open scoped Classical

theorem rationalSign_eq_sturm (x : ℝ) : rationalSign x = (Sturm.sgn x : ℚ) := by
  change (SignType.sign x : ℚ) = (Sturm.sgn x : ℚ)
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [sign_apply, Sturm.sgn, h, not_lt_of_ge h.le, ne_of_lt h]
  · simp [Sturm.sgn]
  · simp [sign_apply, Sturm.sgn, h]

/-- Literal sum over distinct real roots equals a computation using only
polynomial arithmetic, zero tests, degrees and leading-coefficient signs. -/
theorem tarskiQuery_eq_remainder_variation (H Q : ℝ[X]) :
    tarskiQuery H Q = (Sturm.seqVarRSturm H (H.derivative * Q) : ℚ) := by
  rw [← Sturm.sturm_tarski_R]
  simp only [tarskiQuery, Sturm.tarskiQuery_R, Int.cast_sum, rationalSign_eq_sturm]

theorem exists_sign_condition_iff_remainder_variation {ι : Type*} [Fintype ι]
    (p : ι → ℝ[X]) (Φ : (ι → SignType) → Prop) :
    (∃ x : ℝ, Φ (fun i => SignType.sign ((p i).eval x))) ↔
      ∃ σ : ι → SignType, Φ σ ∧
        0 < ∑ e : ι → Fin 3, (∏ i, selectorCoeff (σ i) (e i)) *
          (Sturm.seqVarRSturm (samplingPolynomial (familyProduct p))
            ((samplingPolynomial (familyProduct p)).derivative * exponentPolynomial p e) : ℚ) := by
  classical
  simpa only [tarskiQuery_eq_remainder_variation] using exists_sign_condition_iff_queries p Φ

end
end SPLP.RealElimination
