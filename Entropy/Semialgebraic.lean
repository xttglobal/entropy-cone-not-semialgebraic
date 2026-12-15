/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Finite Boolean polynomial sign descriptions, with arbitrary real coefficients.
Projection closure is a separate theorem.
-/
namespace Entropy

/-- Semialgebraic sets as finite Boolean combinations of polynomial sign conditions. -/
inductive IsSemialgebraic {ι : Type*} : Set (ι → ℝ) → Prop
  | positive (p : MvPolynomial ι ℝ) : IsSemialgebraic {x | 0 < p.eval x}
  | zero (p : MvPolynomial ι ℝ) : IsSemialgebraic {x | p.eval x = 0}
  | union {s t} : IsSemialgebraic s → IsSemialgebraic t → IsSemialgebraic (s ∪ t)
  | inter {s t} : IsSemialgebraic s → IsSemialgebraic t → IsSemialgebraic (s ∩ t)
  | compl {s} : IsSemialgebraic s → IsSemialgebraic sᶜ

theorem isSemialgebraic_univ {ι : Type*} :
    IsSemialgebraic (Set.univ : Set (ι → ℝ)) := by
  simpa using IsSemialgebraic.zero (0 : MvPolynomial ι ℝ)

theorem isSemialgebraic_empty {ι : Type*} :
    IsSemialgebraic (∅ : Set (ι → ℝ)) := by
  simpa using (isSemialgebraic_univ (ι := ι)).compl

theorem isSemialgebraic_nonnegative {ι : Type*} (p : MvPolynomial ι ℝ) :
    IsSemialgebraic {x | 0 ≤ p.eval x} := by
  have h := (IsSemialgebraic.positive p).union (IsSemialgebraic.zero p)
  convert h using 1
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_union]
  exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)

end Entropy
