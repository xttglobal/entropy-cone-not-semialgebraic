/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

/-! A finite nonnegative alternative for the geometric sign-grid proof.
The proof uses separation of a compact simplex image from the positive cone. -/
noncomputable section
open scoped BigOperators Classical
open Set Finset
namespace DiscreteEntropy.Approximation.Corner.SignGrid

theorem nonnegative_alternative {I J : Type*} [Fintype I] [Fintype J]
    (M : I → J → ℝ)
    (hno : ∀ u : J → ℝ, (∀ j, 0 ≤ u j) →
      (∀ i, ∑ j, M i j * u j ≤ 0) → u = 0) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ j, 0 < ∑ i, w i * M i j := by
  let L : (J → ℝ) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun u i => -(∑ j, M i j * u j)
      map_add' := by intro u v; ext i; simp [mul_add, sum_add_distrib]; ring
      map_smul' := by intro a u; ext i; simp [mul_left_comm, ← mul_sum] }
  have hdis : Disjoint (L '' stdSimplex ℝ J) (ProperCone.positive ℝ (I → ℝ)) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨u,hu,rfl⟩ hx
    have hz : u = 0 := hno u hu.1 (by
      intro i
      have hi : 0 ≤ L u i := hx i
      change 0 ≤ -(∑ j, M i j * u j) at hi
      linarith only [hi])
    subst u
    simpa using hu.2
  obtain ⟨f,hf,hfneg⟩ := (ProperCone.positive ℝ (I → ℝ)).hyperplane_separation
    ((convex_stdSimplex ℝ J).linear_image L)
    ((isCompact_stdSimplex ℝ J).image L.continuous_of_finiteDimensional) hdis
  let w : I → ℝ := fun i => f (Pi.single i 1)
  have heval (x : I → ℝ) : f x = ∑ i, w i * x i := by
    nth_rewrite 1 [pi_eq_sum_univ' x]
    simp only [map_sum, map_smul, smul_eq_mul]
    apply sum_congr rfl
    intro i _
    exact mul_comm _ _
  refine ⟨w,?_,?_⟩
  · intro i
    apply hf
    intro k
    simp only [Pi.zero_apply, Pi.single_apply]
    split_ifs <;> norm_num
  · intro j
    have hh := hfneg (L (Pi.single j 1))
      ⟨Pi.single j 1, single_mem_stdSimplex ℝ j, rfl⟩
    rw [heval] at hh
    have he (i : I) : L (Pi.single j 1) i = -M i j := by
      simp [L, Pi.single_apply]
    simp_rw [he, mul_neg] at hh
    rw [sum_neg_distrib] at hh
    linarith only [hh]

/-- The factor-two matrix alternative used for conjunctions of two signs. -/
theorem pair_alternative {I J : Type*} [Fintype I] [Fintype J]
    (A B : I → J → ℝ)
    (hno : ∀ u v : J → ℝ, (∀ j, 0 ≤ u j) → (∀ j, 0 ≤ v j) →
      (∀ i, ∑ j, A i j * u j ≤ 2 * ∑ j, B i j * v j) →
      (∀ i, ∑ j, B i j * v j ≤ 2 * ∑ j, A i j * u j) →
      u = 0 ∧ v = 0) :
    ∃ w z : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ z i) ∧
      ∀ j, 2 * (∑ i, (z i * A i j + w i * B i j)) <
        ∑ i, (w i * A i j + z i * B i j) := by
  let M : I ⊕ I → J ⊕ J → ℝ := fun i j =>
    match i,j with
    | .inl i,.inl j => A i j
    | .inl i,.inr j => -2 * B i j
    | .inr i,.inl j => -2 * A i j
    | .inr i,.inr j => B i j
  have hM : ∀ t : J ⊕ J → ℝ, (∀ j, 0 ≤ t j) →
      (∀ i, ∑ j, M i j * t j ≤ 0) → t = 0 := by
    intro t ht hm
    have hleft (i : I) : (∑ j, A i j * t (.inl j)) ≤
        2 * ∑ j, B i j * t (.inr j) := by
      have hh := hm (.inl i)
      simp only [Fintype.sum_sum_type, M] at hh
      simp_rw [mul_assoc, ← mul_sum] at hh
      linarith only [hh]
    have hright (i : I) : (∑ j, B i j * t (.inr j)) ≤
        2 * ∑ j, A i j * t (.inl j) := by
      have hh := hm (.inr i)
      simp only [Fintype.sum_sum_type, M] at hh
      simp_rw [mul_assoc, ← mul_sum] at hh
      linarith only [hh]
    obtain ⟨hl,hr⟩ := hno (fun j => t (.inl j)) (fun j => t (.inr j))
      (fun j => ht (.inl j)) (fun j => ht (.inr j)) hleft hright
    funext j
    cases j with
    | inl j => exact congrFun hl j
    | inr j => exact congrFun hr j
  obtain ⟨a,ha,hpos⟩ := nonnegative_alternative M hM
  refine ⟨(fun i => a (.inl i)),(fun i => a (.inr i)),
    (fun i => ha (.inl i)),(fun i => ha (.inr i)),?_⟩
  intro j
  have hl := hpos (.inl j)
  have hr := hpos (.inr j)
  simp only [Fintype.sum_sum_type, M] at hl hr
  have hfactor (x y : ℝ) : x * (-2*y) = -2*(x*y) := by ring
  simp_rw [hfactor, ← mul_sum] at hl hr
  rw [sum_add_distrib, sum_add_distrib]
  linarith only [hl,hr]

end DiscreteEntropy.Approximation.Corner.SignGrid
