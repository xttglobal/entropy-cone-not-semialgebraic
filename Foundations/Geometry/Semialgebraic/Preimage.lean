/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Geometry.Semialgebraic.Basic

/-! Polynomial substitution and its affine-plane specialization,
using the actual real polynomial atoms of `IsSemialgebraic`. Coste, *An Introduction to
Semialgebraic Geometry*, §2.1.1, printed p.26 lists polynomial inverse-image
closure: https://perso.univ-rennes1.fr/michel.coste/polyens/SAG.pdf .
No rank hypothesis is required. -/

namespace Foundations.Geometry
open Set MvPolynomial

/-- Inverse images by arbitrary polynomial maps preserve semialgebraicity. -/
theorem IsSemialgebraic.polynomial_preimage
    {n m : ℕ} {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S)
    (q : Fin n → RealPolynomial m) :
    IsSemialgebraic ((fun x i => MvPolynomial.eval x (q i)) ⁻¹' S) := by
  induction hS with
  | zero p =>
    have heq : (fun x i => MvPolynomial.eval x (q i)) ⁻¹' {x | eval x p = 0} =
        {x | eval x (eval₂ C q p) = 0} := by
      ext x
      change (eval₂ (RingHom.id ℝ) (fun i => eval₂ (RingHom.id ℝ) x (q i)) p = 0) ↔ _
      rw [eval₂_assoc]
      rfl
    rw [heq]
    exact IsSemialgebraic.zero _
  | positive p =>
    have heq : (fun x i => MvPolynomial.eval x (q i)) ⁻¹' {x | 0 < eval x p} =
        {x | 0 < eval x (eval₂ C q p)} := by
      ext x
      change (0 < eval₂ (RingHom.id ℝ) (fun i => eval₂ (RingHom.id ℝ) x (q i)) p) ↔ _
      rw [eval₂_assoc]
      rfl
    rw [heq]
    exact IsSemialgebraic.positive _
  | union _ _ ih ih' => exact ih.union ih'
  | compl _ ih => exact ih.compl

/-- Affine planes, including constant maps and linearly dependent directions. -/
theorem IsSemialgebraic.affinePlane_preimage
    {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S)
    (b e₁ e₂ : Fin n → ℝ) :
    IsSemialgebraic ((fun x : Fin 2 → ℝ => fun i => b i + e₁ i * x 0 + e₂ i * x 1) ⁻¹' S) := by
  have h := hS.polynomial_preimage (m := 2)
    (fun i => C (b i) + C (e₁ i) * X (0 : Fin 2) + C (e₂ i) * X (1 : Fin 2))
  have heval : (fun x : Fin 2 → ℝ => fun i =>
      eval x (C (b i) + C (e₁ i) * X (0 : Fin 2) + C (e₂ i) * X (1 : Fin 2))) =
      (fun x : Fin 2 → ℝ => fun i => b i + e₁ i * x 0 + e₂ i * x 1) := by
    funext x i
    simp only [eval_add, eval_mul, eval_C, eval_X]
  rw [heval] at h
  exact h

/-- This also covers affine maps from every finite-dimensional real space. -/
theorem IsSemialgebraic.affine_preimage
    {n m : ℕ} {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S)
    (b : Fin n → ℝ) (A : Fin n → Fin m → ℝ) :
    IsSemialgebraic ((fun x : Fin m → ℝ => fun i => b i + ∑ j, A i j * x j) ⁻¹' S) := by
  have h := hS.polynomial_preimage (fun i => C (b i) + ∑ j, C (A i j) * X j)
  have heval : (fun x : Fin m → ℝ => fun i =>
      eval x (C (b i) + ∑ j, C (A i j) * X j)) =
      (fun x : Fin m → ℝ => fun i => b i + ∑ j, A i j * x j) := by
    funext x i
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_sum]
  rw [heval] at h
  exact h

end Foundations.Geometry
