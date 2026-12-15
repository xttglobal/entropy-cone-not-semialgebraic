/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.ProjectionDiscriminant
import DiscreteEntropy.OpenProjectionBoundary
import DiscreteEntropy.ProjectionBoundaryDegree
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! One-coordinate projection of an open set with polynomial frontier.
This is the coefficient-uniform degree step, independent of entropy. -/
noncomputable section
open Set MvPolynomial
namespace DiscreteEntropy.ProjectionBoundary

theorem continuous_vertical_eval {n : ℕ}
    (p : Polynomial (MvPolynomial (Fin n) ℝ)) :
    Continuous (fun z : (Fin n → ℝ) × ℝ => p.eval₂ (eval z.1) z.2) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval₂_add, Pi.add_def] using hp.add hq
  | monomial k a =>
    simpa only [Polynomial.eval₂_monomial, Pi.mul_def, Pi.pow_def, Function.comp_def] using
      (a.continuous_eval.comp continuous_fst).mul (continuous_snd.pow k)

theorem continuous_vertical_cons (n : ℕ) :
    Continuous (fun z : (Fin n → ℝ) × ℝ => (Fin.cons z.2 z.1 : Fin (n + 1) → ℝ)) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_snd
  · exact (continuous_apply j).comp continuous_fst

theorem continuous_vertical_split (n : ℕ) :
    Continuous (fun v : Fin (n + 1) → ℝ => (Fin.tail v, v 0)) :=
  (continuous_pi (fun i => continuous_apply i.succ)).prodMk (continuous_apply 0)

theorem tail_image_eq_projection {n : ℕ} (O : Set (Fin (n + 1) → ℝ)) :
    Fin.tail '' O = Prod.fst '' ((fun z : (Fin n → ℝ) × ℝ => Fin.cons z.2 z.1) ⁻¹' O) := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨(Fin.tail v, v 0), ?_, rfl⟩
    simpa only [mem_preimage, Fin.cons_self_tail] using hv
  · rintro ⟨⟨u, y⟩, hu, rfl⟩
    exact ⟨Fin.cons y u, hu, by simp⟩

theorem isOpenMap_tail (n : ℕ) : IsOpenMap (Fin.tail : (Fin (n + 1) → ℝ) → _) := by
  intro O hO
  rw [tail_image_eq_projection]
  exact isOpenMap_fst _ (hO.preimage (continuous_vertical_cons n))

theorem compact_closure_tail_image {n : ℕ} {O : Set (Fin (n + 1) → ℝ)}
    (hc : IsCompact (closure O)) : IsCompact (closure (Fin.tail '' O)) := by
  have ht : Continuous (Fin.tail : (Fin (n + 1) → ℝ) → _) :=
    continuous_pi (fun i => continuous_apply i.succ)
  rw [← image_closure_of_isCompact hc ht.continuousOn]
  exact hc.image ht

/-- Removing the first coordinate of a bounded open set costs only a quadratic
degree increase in its nonzero frontier polynomial. -/
theorem exists_projection_frontier_polynomial {n : ℕ}
    (O : Set (Fin (n + 1) → ℝ)) (hO : IsOpen O)
    (hc : IsCompact (closure O)) (P : MvPolynomial (Fin (n + 1)) ℝ)
    (hP : P ≠ 0) (hz : ∀ v ∈ frontier O, eval v P = 0) :
    ∃ F : MvPolynomial (Fin n) ℝ, F ≠ 0 ∧
      F.totalDegree ≤ 4 * (P.totalDegree + 1) ^ 2 ∧
      ∀ x ∈ frontier (Fin.tail '' O), eval x F = 0 := by
  classical
  obtain ⟨Q, hQ, hsq, hdeg, hzeros⟩ := exists_squarefree_boundary_polynomial P hP
  let q := finSuccEquiv ℝ n Q
  have hq0 : q ≠ 0 := by
    intro h
    apply hQ
    exact (finSuccEquiv ℝ n).injective (by simpa only [map_zero] using h)
  have hqsq : Squarefree q := squarefree_ringEquiv (finSuccEquiv ℝ n).toRingEquiv hsq
  let U : Set ((Fin n → ℝ) × ℝ) := (fun z => Fin.cons z.2 z.1) ⁻¹' O
  have hU : IsOpen U := hO.preimage (continuous_vertical_cons n)
  have hUb : Bornology.IsBounded U :=
    (hc.image (continuous_vertical_split n)).isBounded.subset (by
      intro z hzU
      exact ⟨Fin.cons z.2 z.1, subset_closure hzU, by simp⟩)
  have hproj : Prod.fst '' U = Fin.tail '' O := (tail_image_eq_projection O).symm
  have heval (x : Fin n → ℝ) (y : ℝ) :
      q.eval₂ (eval x) y = eval (Fin.cons y x) Q := by
    rw [Polynomial.eval₂_eq_eval_map]
    exact (eval_eq_eval_mv_eval' x y Q).symm
  have hcrit (x : Fin n → ℝ) (hx : x ∈ frontier (Fin.tail '' O)) :
      ∃ y, q.eval₂ (eval x) y = 0 ∧ q.derivative.eval₂ (eval x) y = 0 := by
    obtain ⟨y, _, hy, hdy⟩ := frontier_projection_has_vertical_critical hU hUb.isCompact_closure
      (continuous_vertical_eval q) (continuous_vertical_eval q.derivative)
      (fun z _ => by
        simpa only [Polynomial.eval₂_eq_eval_map, Polynomial.derivative_map] using
          (q.map (eval z.1)).hasDerivAt z.2)
      (fun z hzU => by
        rw [heval]
        exact (hzeros _).mpr (hz _ ((continuous_vertical_cons n).frontier_preimage_subset O hzU)))
      (by simpa only [hproj] using hx)
    exact ⟨y, hy, hdy⟩
  by_cases hm : q.natDegree = 0
  · have hqC := Polynomial.eq_C_of_natDegree_eq_zero hm
    refine ⟨q.coeff 0, ?_, ?_, ?_⟩
    · intro h
      exact hq0 (by simpa only [h, Polynomial.C_0] using hqC)
    · have hd := (coefficient_finSucc_degree_le Q 0).trans hdeg
      change (q.coeff 0).totalDegree ≤ 4 * (P.totalDegree + 1) ^ 2
      nlinarith
    · intro x hx
      obtain ⟨y, hy, _⟩ := hcrit x hx
      rwa [hqC, Polynomial.eval₂_C] at hy
  · letI : NormalizedGCDMonoid (MvPolynomial (Fin n) ℝ) := Nonempty.some inferInstance
    refine ⟨q.resultant q.derivative,
      squarefree_derivative_resultant_ne_zero
        (K := FractionRing (MvPolynomial (Fin n) ℝ)) q hqsq, ?_, ?_⟩
    · have hd := derivative_resultant_degree_le Q
      change (q.resultant q.derivative).totalDegree ≤ 2 * Q.totalDegree ^ 2 at hd
      nlinarith
    · intro x hx
      obtain ⟨y, hy, hdy⟩ := hcrit x hx
      exact resultant_specialization_zero q q.derivative (eval x) y (Or.inl hm) hy hdy

end DiscreteEntropy.ProjectionBoundary
