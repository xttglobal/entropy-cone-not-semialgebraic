/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Geometry.Semialgebraic.Basic
import Mathlib.Topology.Order.OrderClosed

/-! A nonzero polynomial vanishing on the entire frontier.
The proof uses the Boolean atom definition of `IsSemialgebraic`; complements preserve
frontiers and unions multiply nonzero polynomial witnesses. -/

namespace Foundations.Geometry
open Set MvPolynomial

/-- Every semialgebraic frontier is contained in one nonzero polynomial zero set. -/
theorem IsSemialgebraic.exists_polynomial_frontier
    {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S) :
    ∃ p : MvPolynomial (Fin n) ℝ, p ≠ 0 ∧
      ∀ x ∈ frontier S, MvPolynomial.eval x p = 0 := by
  induction hS with
  | zero p =>
    by_cases hp : p = 0
    · subst p
      refine ⟨1, one_ne_zero, ?_⟩
      simp
    · refine ⟨p, hp, ?_⟩
      exact (isClosed_eq (MvPolynomial.continuous_eval p) continuous_const).frontier_subset
  | positive p =>
    by_cases hp : p = 0
    · subst p
      refine ⟨1, one_ne_zero, ?_⟩
      simp
    · refine ⟨p, hp, ?_⟩
      intro x hx
      exact (frontier_lt_subset_eq continuous_const (MvPolynomial.continuous_eval p) hx).symm
  | @union S T _ _ ih ih' =>
    obtain ⟨p, hp, h⟩ := ih
    obtain ⟨q, hq, h'⟩ := ih'
    refine ⟨p*q, mul_ne_zero hp hq, ?_⟩
    intro x hx
    rcases frontier_union_subset S T hx with hx | hx
    · simp only [map_mul, h x hx.1, zero_mul]
    · simp only [map_mul, h' x hx.2, mul_zero]
  | compl _ ih =>
    simpa only [frontier_compl] using ih

end Foundations.Geometry
