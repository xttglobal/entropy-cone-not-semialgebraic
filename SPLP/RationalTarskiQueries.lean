/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RationalSturmEndpoints
import SPLP.PolynomialSturmFuel

namespace SPLP.RealElimination
noncomputable section
open Set Polynomial
open scoped Classical
variable {ι : Type*} {C : PolynomialSignDomain ι}

theorem rational_sturmSeqFuel (n : ℕ) {p q : (ι → ℝ) → ℝ[X]}
    (hp : RationalPolynomial C p) (hq : RationalPolynomial C q) :
    FiniteListFamily C (RationalPolynomial C) (fun x => sturmSeqFuel n (p x) (q x)) := by
  induction n generalizing p q with
  | zero => exact .nil
  | succ n ih =>
    have ht := ih hq (hp.neg.remainder hq)
    have h := FiniteListFamily.branch {x | p x = 0} hp.zero_set
      FiniteListFamily.nil (FiniteListFamily.cons hp ht)
    apply h.congr
    intro x
    by_cases hx : p x = 0
    · simp only [sturmSeqFuel, mem_setOf_eq, if_pos hx]
    · simp only [sturmSeqFuel, mem_setOf_eq, if_neg hx]

/-- The literal real-root sign sum is a finitely piecewise rational
function of any uniformly bounded piecewise-rational polynomial inputs.
There is no nonzero, squarefree or genericity premise. -/
theorem RationalPolynomial.tarskiQuery {p q : (ι → ℝ) → ℝ[X]}
    (hp : RationalPolynomial C p) (hq : RationalPolynomial C q) :
    PiecewiseRational C (fun x => (SPLP.RealElimination.tarskiQuery (p x) (q x) : ℝ)) := by
  have hsecond := hp.derivative.mul hq
  obtain ⟨D, hD⟩ := hsecond.bounded
  have h := rational_seqVarR (rational_sturmSeqFuel (D + 2) hp hsecond)
  apply h.congr
  intro x
  exact_mod_cast (tarskiQuery_eq_fuel (p x) (q x) (hD x)).symm

end
end SPLP.RealElimination
