/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic

/-! Compact sublevels are approximated by bounded open strict sublevels with
a quadratic cutoff. Empty interior and arbitrary real coefficients are allowed. -/
noncomputable section
open Set Metric
open scoped BigOperators
namespace DiscreteEntropy.ProjectionBoundary

theorem exists_strict_sublevel_threshold {X : Type*} [MetricSpace X]
    (f : X → ℝ) (hf : Continuous f) (K : Set X) (hK : IsCompact K)
    (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧
      ∀ x ∈ K, f x < δ → infDist x {y | f y ≤ 0} < η := by
  let A := K ∩ {x | η ≤ infDist x {y | f y ≤ 0}}
  have hA : IsCompact A := hK.inter_right
    (isClosed_le continuous_const (continuous_infDist_pt _))
  by_cases hne : A.Nonempty
  · obtain ⟨a, ha, hmin⟩ := hA.exists_isMinOn hne hf.continuousOn
    have hfa : 0 < f a := by
      by_contra hn
      have he : a ∈ {y | f y ≤ 0} := le_of_not_gt hn
      have hz := infDist_zero_of_mem he
      have hh : η ≤ infDist a {y | f y ≤ 0} := ha.2
      rw [hz] at hh
      exact (not_le_of_gt hη) hh
    refine ⟨min η (f a), lt_min hη hfa, min_le_left _ _, ?_⟩
    intro x hx hfx
    by_contra hn
    have hm := hmin (show x ∈ A from ⟨hx, le_of_not_gt hn⟩)
    exact (not_lt_of_ge hm) (hfx.trans_le (min_le_right _ _))
  · refine ⟨η, hη, le_rfl, ?_⟩
    intro x hx _
    by_contra hn
    exact hne ⟨x, hx, le_of_not_gt hn⟩

def squareSum {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, x i ^ 2

theorem squareSum_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ squareSum x :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (x i))

theorem continuous_squareSum (n : ℕ) : Continuous (squareSum : (Fin n → ℝ) → ℝ) := by
  unfold squareSum
  fun_prop

theorem norm_le_squareSum_add_one {n : ℕ} (x : Fin n → ℝ) : ‖x‖ ≤ squareSum x + 1 := by
  apply (pi_norm_le_iff_of_nonneg (by linarith [squareSum_nonneg x])).mpr
  intro i
  have hi : x i ^ 2 ≤ squareSum x :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (|x i| - 1), sq_abs (x i), abs_nonneg (x i)]

theorem compact_squareSum_sublevel (n : ℕ) (r : ℝ) :
    IsCompact {x : Fin n → ℝ | squareSum x ≤ r} := by
  apply (isCompact_closedBall (0 : Fin n → ℝ) (r + 1)).of_isClosed_subset
    (isClosed_le (continuous_squareSum n) continuous_const)
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  have hx' : squareSum x ≤ r := hx
  exact (norm_le_squareSum_add_one x).trans (by linarith)

theorem exists_squareSum_bound {n : ℕ} (E : Set (Fin n → ℝ))
    (hE : IsCompact E) (hne : E.Nonempty) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ E, squareSum x < r := by
  obtain ⟨a, _, hmax⟩ := hE.exists_isMaxOn hne (continuous_squareSum n).continuousOn
  refine ⟨squareSum a + 1, by linarith [squareSum_nonneg a], ?_⟩
  intro x hx
  have hh : squareSum x ≤ squareSum a := hmax hx
  linarith

/-- The strict sublevel with one quadratic cutoff approximates every compact
nonempty polynomial sublevel from outside. The thresholds may depend on all
coefficients; the boundary degree will not. -/
theorem exists_bounded_open_sublevel {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (hE : IsCompact {x | MvPolynomial.eval x P ≤ 0})
    (hne : ({x | MvPolynomial.eval x P ≤ 0} : Set (Fin n → ℝ)).Nonempty)
    (η : ℝ) (hη : 0 < η) :
    ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ η ∧
      let O := {x | MvPolynomial.eval x P < δ ∧ squareSum x < r}
      IsOpen O ∧ IsCompact (closure O) ∧ {x | MvPolynomial.eval x P ≤ 0} ⊆ O ∧
      ∀ x ∈ O, ∃ w, MvPolynomial.eval w P ≤ 0 ∧ dist x w < η := by
  obtain ⟨r, hr, hEr⟩ := exists_squareSum_bound _ hE hne
  obtain ⟨δ, hδ, hδη, hnear⟩ := exists_strict_sublevel_threshold
    (fun x => MvPolynomial.eval x P) P.continuous_eval
    {x | squareSum x ≤ r} (compact_squareSum_sublevel n r) η hη
  refine ⟨r, δ, hr, hδ, hδη, ?_, ?_, ?_, ?_⟩
  · exact (isOpen_lt P.continuous_eval continuous_const).inter
      (isOpen_lt (continuous_squareSum n) continuous_const)
  · exact ((compact_squareSum_sublevel n r).isBounded.subset
      (fun x hx => hx.2.le)).isCompact_closure
  · intro x hx
    exact ⟨hx.trans_lt hδ, hEr x hx⟩
  · intro x hx
    exact (infDist_lt_iff hne).mp (hnear x hx.2.le hx.1)

end DiscreteEntropy.ProjectionBoundary
