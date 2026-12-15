/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.AlgebraicApproximation
import Mathlib.RingTheory.MvPolynomial.Basic

/-! Finite Boolean polynomial descriptions, counting distinct input polynomials.
There is no bound on coefficient magnitudes or on repeated Boolean operations. -/
noncomputable section
open Set MvPolynomial
namespace DiscreteEntropy.Approximation

inductive Formula where
  | zero (p : MvPolynomial (Fin 2) ℝ)
  | positive (p : MvPolynomial (Fin 2) ℝ)
  | union (f g : Formula)
  | compl (f : Formula)

def Formula.realize : Formula → Set Plane
  | .zero p => {x | eval x p = 0}
  | .positive p => {x | 0 < eval x p}
  | .union f g => f.realize ∪ g.realize
  | .compl f => f.realizeᶜ

def Formula.atoms : Formula → Finset (MvPolynomial (Fin 2) ℝ)
  | .zero p => {p}
  | .positive p => {p}
  | .union f g => f.atoms ∪ g.atoms
  | .compl f => f.atoms

/-- The actual finite Boolean syntax has at most `s` distinct polynomials,
each of total degree at most `d`, with arbitrary real coefficients. -/
def HasFormat (s d : ℕ) (A : Set Plane) : Prop :=
  ∃ f : Formula, f.realize = A ∧ f.atoms.card ≤ s ∧
    ∀ p ∈ f.atoms, p.totalDegree ≤ d

theorem Formula.frontier_atom (f : Formula) {x : Plane} (hx : x ∈ frontier f.realize) :
    ∃ p ∈ f.atoms, p ≠ 0 ∧ eval x p = 0 := by
  induction f with
  | zero p =>
    by_cases hp : p = 0
    · subst p; simp [realize] at hx
    · exact ⟨p, by simp [atoms], hp,
        (isClosed_eq (MvPolynomial.continuous_eval p) continuous_const).frontier_subset hx⟩
  | positive p =>
    by_cases hp : p = 0
    · subst p; simp [realize] at hx
    · exact ⟨p, by simp [atoms], hp,
        (frontier_lt_subset_eq continuous_const (MvPolynomial.continuous_eval p) hx).symm⟩
  | union f g ih ih' =>
    rcases frontier_union_subset f.realize g.realize hx with h | h
    · obtain ⟨p, hp, hn, hz⟩ := ih h.1
      exact ⟨p, Finset.mem_union_left _ hp, hn, hz⟩
    · obtain ⟨p, hp, hn, hz⟩ := ih' h.2
      exact ⟨p, Finset.mem_union_right _ hp, hn, hz⟩
  | compl f ih =>
    apply ih
    simpa only [realize, frontier_compl] using hx

/-- Multiplying the distinct nonzero atoms supplies a bounded-degree
frontier equation, including formulas with identically zero atoms. -/
theorem HasFormat.frontier_polynomial {s d : ℕ} {A : Set Plane}
    (h : HasFormat s d A) :
    ∃ p : MvPolynomial (Fin 2) ℝ, p ≠ 0 ∧ p.totalDegree ≤ s*d ∧
      ∀ x ∈ frontier A, eval x p = 0 := by
  classical
  obtain ⟨f, rfl, hcard, hdeg⟩ := h
  let t := f.atoms.filter (fun p => p ≠ 0)
  refine ⟨∏ p ∈ t, p, Finset.prod_ne_zero_iff.mpr (fun p hp => (Finset.mem_filter.mp hp).2), ?_, ?_⟩
  · calc
      (∏ p ∈ t, p).totalDegree ≤ ∑ p ∈ t, p.totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _p ∈ t, d := Finset.sum_le_sum (fun p hp => hdeg p (Finset.mem_filter.mp hp).1)
      _ = t.card*d := by simp
      _ ≤ s*d := Nat.mul_le_mul_right d ((Finset.card_filter_le _ _).trans hcard)
  · intro x hx
    obtain ⟨p, hp, hn, hz⟩ := f.frontier_atom hx
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨hp, hn⟩) hz

end DiscreteEntropy.Approximation
