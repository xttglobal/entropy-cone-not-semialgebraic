/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.PolynomialProjectionBoundary

/-! Iterated open-set projection with an explicit degree budget. -/
noncomputable section
open Set MvPolynomial
namespace DiscreteEntropy.ProjectionBoundary

/-- Discard the first k real coordinates. The retained block has size n. -/
def dropCoordinates (n : ℕ) : (k : ℕ) → (Fin (n + k) → ℝ) → (Fin n → ℝ)
  | 0 => id
  | k + 1 => dropCoordinates n k ∘ Fin.tail

def projectionBudget (k D : ℕ) : ℕ := (8 * (D + 1)) ^ (2 ^ k)

theorem projectionBudget_step (k D : ℕ) :
    projectionBudget k (4 * (D + 1) ^ 2) ≤ projectionBudget (k + 1) D := by
  have hs : 1 ≤ (D + 1) ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  have hb : 8 * (4 * (D + 1) ^ 2 + 1) ≤ (8 * (D + 1)) ^ 2 := by
    rw [mul_pow]
    norm_num
    omega
  calc
    projectionBudget k (4 * (D + 1) ^ 2) ≤ ((8 * (D + 1)) ^ 2) ^ (2 ^ k) :=
      Nat.pow_le_pow_left hb (2 ^ k)
    _ = projectionBudget (k + 1) D := by
      change ((8 * (D + 1)) ^ 2) ^ (2 ^ k) = (8 * (D + 1)) ^ (2 ^ (k + 1))
      rw [← pow_mul, show 2 * 2 ^ k = 2 ^ (k + 1) by rw [pow_succ]; omega]

theorem continuous_dropCoordinates (n k : ℕ) : Continuous (dropCoordinates n k) := by
  induction k with
  | zero => exact continuous_id
  | succ k ih =>
    exact ih.comp (continuous_pi (fun i => continuous_apply i.succ))

theorem isOpenMap_dropCoordinates (n k : ℕ) : IsOpenMap (dropCoordinates n k) := by
  induction k with
  | zero => exact IsOpenMap.id
  | succ k ih => exact ih.comp (isOpenMap_tail _)

theorem compact_closure_dropCoordinates {n k : ℕ} {O : Set (Fin (n + k) → ℝ)}
    (hc : IsCompact (closure O)) : IsCompact (closure (dropCoordinates n k '' O)) := by
  rw [← image_closure_of_isCompact hc (continuous_dropCoordinates n k).continuousOn]
  exact hc.image (continuous_dropCoordinates n k)

/-- A fixed number of eliminated coordinates gives a polynomial degree budget
in the original boundary degree. All intermediate sets remain open. -/
theorem exists_iterated_frontier_polynomial (n k D : ℕ)
    (O : Set (Fin (n + k) → ℝ)) (hO : IsOpen O) (hc : IsCompact (closure O))
    (P : MvPolynomial (Fin (n + k)) ℝ) (hP : P ≠ 0) (hD : P.totalDegree ≤ D)
    (hz : ∀ x ∈ frontier O, eval x P = 0) :
    ∃ F : MvPolynomial (Fin n) ℝ, F ≠ 0 ∧
      F.totalDegree + 1 ≤ projectionBudget k D ∧
      ∀ x ∈ frontier (dropCoordinates n k '' O), eval x F = 0 := by
  induction k generalizing D with
  | zero =>
    refine ⟨P, hP, ?_, ?_⟩
    · simp only [projectionBudget, pow_zero, pow_one]
      omega
    · intro x hx
      apply hz x
      simpa only [dropCoordinates, image_id] using hx
  | succ k ih =>
    obtain ⟨Q, hQ, hQD, hQz⟩ := exists_projection_frontier_polynomial O hO hc P hP hz
    have hQD' : Q.totalDegree ≤ 4 * (D + 1) ^ 2 := by nlinarith
    obtain ⟨F, hF, hFD, hFz⟩ := ih (4 * (D + 1) ^ 2)
      (Fin.tail '' O) (isOpenMap_tail _ O hO) (compact_closure_tail_image hc) Q hQ hQD' hQz
    refine ⟨F, hF, hFD.trans (projectionBudget_step k D), ?_⟩
    simpa only [dropCoordinates, image_comp, image_image] using hFz

/-- Taking closure preserves the frontier certificate and gives a compact
output set suitable for the entropy approximation theorem. -/
theorem exists_closed_projection_frontier_polynomial (n k D : ℕ)
    (O : Set (Fin (n + k) → ℝ)) (hO : IsOpen O) (hc : IsCompact (closure O))
    (P : MvPolynomial (Fin (n + k)) ℝ) (hP : P ≠ 0) (hD : P.totalDegree ≤ D)
    (hz : ∀ x ∈ frontier O, eval x P = 0) :
    IsCompact (closure (dropCoordinates n k '' O)) ∧
    ∃ F : MvPolynomial (Fin n) ℝ, F ≠ 0 ∧
      F.totalDegree + 1 ≤ projectionBudget k D ∧
      ∀ x ∈ frontier (closure (dropCoordinates n k '' O)), eval x F = 0 := by
  obtain ⟨F, hF, hFD, hFz⟩ := exists_iterated_frontier_polynomial n k D O hO hc P hP hD hz
  exact ⟨compact_closure_dropCoordinates hc, F, hF, hFD,
    fun x hx => hFz x (frontier_closure_subset hx)⟩

end DiscreteEntropy.ProjectionBoundary
