/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Entropy.Semialgebraic
import Foundations.Geometry.Semialgebraic.BoundaryArc

namespace Entropy
open Set

/-- The consumer's Boolean predicate and the shared foundation describe
exactly the same sets, with arbitrary real coefficients in every dimension. -/
theorem isSemialgebraic_iff_foundation {n : ℕ} {S : Set (Fin n → ℝ)} :
    IsSemialgebraic S ↔ Foundations.Geometry.IsSemialgebraic S := by
  constructor
  · intro h
    induction h with
    | positive p => exact .positive p
    | zero p => exact .zero p
    | union _ _ hs ht => exact hs.union ht
    | inter _ _ hs ht => exact hs.inter ht
    | compl _ hs => exact hs.compl
  · intro h
    induction h with
    | positive p => exact .positive p
    | zero p => exact .zero p
    | union _ _ hs ht => exact hs.union ht
    | compl _ hs => exact hs.compl

theorem IsSemialgebraic.polynomial_preimage {n m : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsSemialgebraic S) (q : Fin n → MvPolynomial (Fin m) ℝ) :
    IsSemialgebraic ((fun x i => MvPolynomial.eval x (q i)) ⁻¹' S) :=
  isSemialgebraic_iff_foundation.mpr
    ((isSemialgebraic_iff_foundation.mp hS).polynomial_preimage q)

theorem IsSemialgebraic.affinePlane_preimage {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsSemialgebraic S) (b e₁ e₂ : Fin n → ℝ) :
    IsSemialgebraic ((fun x : Fin 2 → ℝ => fun i => b i + e₁ i * x 0 + e₂ i * x 1) ⁻¹' S) :=
  isSemialgebraic_iff_foundation.mpr
    ((isSemialgebraic_iff_foundation.mp hS).affinePlane_preimage b e₁ e₂)

theorem IsSemialgebraic.exists_polynomial_frontier {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsSemialgebraic S) :
    ∃ p : MvPolynomial (Fin n) ℝ, p ≠ 0 ∧ ∀ x ∈ frontier S, MvPolynomial.eval x p = 0 :=
  (isSemialgebraic_iff_foundation.mp hS).exists_polynomial_frontier

theorem IsSemialgebraic.exists_polynomial_on_interval {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsSemialgebraic S) (γ : ℝ → Fin n → ℝ) {a b : ℝ} (hab : a < b)
    (hγ : ∀ t ∈ Ioo a b, γ t ∈ frontier S) :
    ∃ p : MvPolynomial (Fin n) ℝ, p ≠ 0 ∧
      ∀ t ∈ Ioo a b, MvPolynomial.eval (γ t) p = 0 :=
  ((isSemialgebraic_iff_foundation.mp hS).exists_polynomial_on_interval γ hab hγ).2

theorem not_semialgebraic_of_frontier_arc {n : ℕ} {S : Set (Fin n → ℝ)}
    (γ : ℝ → Fin n → ℝ) {a b : ℝ} (hab : a < b)
    (hγ : ∀ t ∈ Ioo a b, γ t ∈ frontier S)
    (htrans : ∀ p : MvPolynomial (Fin n) ℝ, p ≠ 0 →
      ∃ t ∈ Ioo a b, MvPolynomial.eval (γ t) p ≠ 0) : ¬IsSemialgebraic S := by
  intro hS
  obtain ⟨p, hp, hvanish⟩ := hS.exists_polynomial_on_interval γ hab hγ
  obtain ⟨t, ht, hne⟩ := htrans p hp
  exact hne (hvanish t ht)

end Entropy
