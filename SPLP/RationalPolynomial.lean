/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RationalSignFunctions
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.BigOperators

namespace SPLP.RealElimination
noncomputable section
open Polynomial Set
open scoped Classical
variable {ι : Type*}

/-- A polynomial family with uniformly bounded degree and finitely piecewise
rational coefficient functions. The uniform bound is independent of parameters. -/
structure RationalPolynomial (C : PolynomialSignDomain ι) (p : (ι → ℝ) → ℝ[X]) : Prop where
  bounded : ∃ D : ℕ, ∀ x, (p x).natDegree ≤ D
  coeff : ∀ k : ℕ, PiecewiseRational C (fun x => (p x).coeff k)

namespace RationalPolynomial
variable {C : PolynomialSignDomain ι} {p q : (ι → ℝ) → ℝ[X]}

theorem const (C : PolynomialSignDomain ι) (p : ℝ[X]) : RationalPolynomial C (fun _ => p) :=
  ⟨⟨p.natDegree, fun _ => le_refl _⟩, fun k => PiecewiseRational.const C (p.coeff k)⟩

theorem congr (hp : RationalPolynomial C p) (he : ∀ x, p x = q x) : RationalPolynomial C q :=
  funext he ▸ hp

theorem C_poly {f : (ι → ℝ) → ℝ} (hf : PiecewiseRational C f) :
    RationalPolynomial C (fun x => Polynomial.C (f x)) := by
  refine ⟨⟨0, fun x => by simp⟩, ?_⟩
  intro k
  by_cases hk : k = 0
  · subst k
    simpa using hf
  · simpa [coeff_C, hk, Ne.symm hk] using PiecewiseRational.const C 0

theorem add (hp : RationalPolynomial C p) (hq : RationalPolynomial C q) :
    RationalPolynomial C (fun x => p x + q x) := by
  obtain ⟨D, hD⟩ := hp.bounded
  obtain ⟨E, hE⟩ := hq.bounded
  exact ⟨⟨max D E, fun x => natDegree_add_le_of_le (hD x) (hE x)⟩,
    fun k => by simpa only [coeff_add] using (hp.coeff k).add (hq.coeff k)⟩

theorem neg (hp : RationalPolynomial C p) : RationalPolynomial C (fun x => -p x) := by
  obtain ⟨D, hD⟩ := hp.bounded
  exact ⟨⟨D, fun x => by simpa only [natDegree_neg] using hD x⟩,
    fun k => by simpa only [coeff_neg] using (hp.coeff k).neg⟩

theorem sub (hp : RationalPolynomial C p) (hq : RationalPolynomial C q) :
    RationalPolynomial C (fun x => p x - q x) := by
  simpa only [sub_eq_add_neg] using hp.add hq.neg

theorem mul (hp : RationalPolynomial C p) (hq : RationalPolynomial C q) :
    RationalPolynomial C (fun x => p x * q x) := by
  obtain ⟨D, hD⟩ := hp.bounded
  obtain ⟨E, hE⟩ := hq.bounded
  refine ⟨⟨D + E, fun x => natDegree_mul_le.trans (Nat.add_le_add (hD x) (hE x))⟩, ?_⟩
  intro k
  simpa only [coeff_mul] using PiecewiseRational.sum (Finset.antidiagonal k)
    (fun ij x => (p x).coeff ij.1 * (q x).coeff ij.2)
    (fun ij _ => (hp.coeff ij.1).mul (hq.coeff ij.2))

theorem derivative (hp : RationalPolynomial C p) :
    RationalPolynomial C (fun x => (p x).derivative) := by
  obtain ⟨D, hD⟩ := hp.bounded
  refine ⟨⟨D, fun x => (natDegree_derivative_le (p x)).trans ((Nat.sub_le _ _).trans (hD x))⟩, ?_⟩
  intro k
  simpa only [coeff_derivative] using (hp.coeff (k + 1)).mul (PiecewiseRational.const C (k + 1))

theorem pow (hp : RationalPolynomial C p) (n : ℕ) :
    RationalPolynomial C (fun x => p x ^ n) := by
  induction n with
  | zero => simpa using const C 1
  | succ n ih => simpa only [pow_succ] using ih.mul hp

theorem ite (S : Set (ι → ℝ)) (hS : C.holds S)
    (hp : RationalPolynomial C p) (hq : RationalPolynomial C q) :
    RationalPolynomial C (fun x => if x ∈ S then p x else q x) := by
  obtain ⟨D, hD⟩ := hp.bounded
  obtain ⟨E, hE⟩ := hq.bounded
  refine ⟨⟨max D E, ?_⟩, ?_⟩
  · intro x
    split_ifs
    · exact (hD x).trans (le_max_left _ _)
    · exact (hE x).trans (le_max_right _ _)
  · intro k
    apply (PiecewiseRational.ite S hS (hp.coeff k) (hq.coeff k)).congr
    intro x
    split_ifs <;> rfl

theorem sum {κ : Type*} (s : Finset κ) (a : κ → (ι → ℝ) → ℝ[X])
    (ha : ∀ i ∈ s, RationalPolynomial C (a i)) :
    RationalPolynomial C (fun x => ∑ i ∈ s, a i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using const C 0
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (ha i (by simp)).add (ih (fun j hj => ha j (by simp [hj])))

theorem prod {κ : Type*} (s : Finset κ) (a : κ → (ι → ℝ) → ℝ[X])
    (ha : ∀ i ∈ s, RationalPolynomial C (a i)) :
    RationalPolynomial C (fun x => ∏ i ∈ s, a i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using const C 1
  | @insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using
      (ha i (by simp)).mul (ih (fun j hj => ha j (by simp [hj])))

end RationalPolynomial
end
end SPLP.RealElimination
