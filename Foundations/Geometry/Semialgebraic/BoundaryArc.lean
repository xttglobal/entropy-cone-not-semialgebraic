/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Geometry.Semialgebraic.Frontier
import Foundations.Geometry.Semialgebraic.Preimage
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Neighborhoods

/-! The frontier witness vanishes on every image
contained in the frontier. No analyticity or transcendence assumption is used. -/

namespace Foundations.Geometry
open Set

/-- In the stronger arbitrary-domain form. -/
theorem IsSemialgebraic.exists_polynomial_on_frontier_image
    {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S)
    {ι : Type*} (γ : ι → Fin n → ℝ) (D : Set ι)
    (hγ : γ '' D ⊆ frontier S) :
    ∃ p : MvPolynomial (Fin n) ℝ, p ≠ 0 ∧
      ∀ x ∈ γ '' D, MvPolynomial.eval x p = 0 := by
  obtain ⟨p, hp, hf⟩ := hS.exists_polynomial_frontier
  exact ⟨p, hp, fun x hx => hf x (hγ hx)⟩

/-- Any map on a nonempty real open interval whose image lies in
 the frontier has a single nonzero polynomial vanishing on its whole image. -/
theorem IsSemialgebraic.exists_polynomial_on_interval
    {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S)
    (γ : ℝ → Fin n → ℝ) {a b : ℝ} (hab : a < b)
    (hγ : ∀ t ∈ Ioo a b, γ t ∈ frontier S) :
    (Ioo a b).Nonempty ∧
      ∃ p : MvPolynomial (Fin n) ℝ, p ≠ 0 ∧
        ∀ t ∈ Ioo a b, MvPolynomial.eval (γ t) p = 0 := by
  obtain ⟨p, hp, hf⟩ := hS.exists_polynomial_frontier
  exact ⟨Set.nonempty_Ioo.mpr hab, p, hp, fun t ht => hf (γ t) (hγ t ht)⟩

/-- Local parameter disk: the ordinary Euclidean open disk in two coordinates. -/
def polynomialDisk (c : Fin 2 → ℝ) (r : ℝ) : Set (Fin 2 → ℝ) :=
  {x | (x 0 - c 0)^2 + (x 1 - c 1)^2 < r^2}

/-- The local parameter disk is given by one strict polynomial inequality. -/
theorem polynomialDisk_semialgebraic (c : Fin 2 → ℝ) (r : ℝ) :
    IsSemialgebraic (polynomialDisk c r) := by
  let p : RealPolynomial 2 := MvPolynomial.C (r^2) -
    ((MvPolynomial.X 0 - MvPolynomial.C (c 0))^2 +
      (MvPolynomial.X 1 - MvPolynomial.C (c 1))^2)
  have heval (x : Fin 2 → ℝ) : MvPolynomial.eval x p =
      r^2 - ((x 0 - c 0)^2 + (x 1 - c 1)^2) := by
    simp only [p, map_sub, map_add, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have heq : {x | 0 < MvPolynomial.eval x p} = polynomialDisk c r := by
    ext x
    simp only [polynomialDisk, mem_setOf_eq, heval, sub_pos]
  exact heq ▸ IsSemialgebraic.positive p

/-- The disk is open in the ambient real plane. -/
theorem polynomialDisk_isOpen (c : Fin 2 → ℝ) (r : ℝ) :
    IsOpen (polynomialDisk c r) := by
  apply isOpen_lt _ continuous_const
  fun_prop

/-- Every open neighbourhood contains a semialgebraic open parameter disk. -/
theorem exists_polynomialDisk_subset {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    {c : Fin 2 → ℝ} (hc : c ∈ U) :
    ∃ r : ℝ, 0 < r ∧ c ∈ polynomialDisk c r ∧
      IsOpen (polynomialDisk c r) ∧ IsSemialgebraic (polynomialDisk c r) ∧
      polynomialDisk c r ⊆ U := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU c hc
  refine ⟨r, hr, ?_, polynomialDisk_isOpen c r, polynomialDisk_semialgebraic c r, ?_⟩
  · simpa only [polynomialDisk, mem_setOf_eq, sub_self, zero_pow (by decide : 2 ≠ 0),
      zero_add] using sq_pos_of_pos hr
  · intro x hx
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    change (x 0 - c 0)^2 + (x 1 - c 1)^2 < r^2 at hx
    rw [Real.dist_eq]
    apply abs_lt_of_sq_lt_sq _ hr.le
    fin_cases i
    · change (x 0 - c 0)^2 < r^2
      nlinarith [sq_nonneg (x 1 - c 1)]
    · change (x 1 - c 1)^2 < r^2
      nlinarith [sq_nonneg (x 0 - c 0)]

/-- Local interface: an arbitrary open coefficient neighbourhood
pulls back to a disk lying in the positive quadrant. The neighbourhood itself
has no semialgebraicity premise. -/
theorem exists_affine_parameterDisk {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (b e₁ e₂ : Fin n → ℝ) {c : Fin 2 → ℝ}
    (hc : (fun i => b i + e₁ i * c 0 + e₂ i * c 1) ∈ U)
    (hc₀ : 0 < c 0) (hc₁ : 0 < c 1) :
    ∃ r : ℝ, 0 < r ∧ c ∈ polynomialDisk c r ∧
      IsOpen (polynomialDisk c r) ∧ IsSemialgebraic (polynomialDisk c r) ∧
      polynomialDisk c r ⊆
        ((fun x : Fin 2 → ℝ => fun i => b i + e₁ i * x 0 + e₂ i * x 1) ⁻¹' U) ∩
        {x | 0 < x 0 ∧ 0 < x 1} := by
  apply exists_polynomialDisk_subset
  · refine (hU.preimage (by fun_prop)).inter ?_
    exact (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt continuous_const (continuous_apply 1))
  · exact ⟨hc, hc₀, hc₁⟩

/-- Restriction to an open parameter set preserves frontier points
inside it, so the polynomial theorem concerns the ambient frontier. -/
theorem open_inter_frontier_subset {X : Type*} [TopologicalSpace X]
    {V S : Set X} (hV : IsOpen V) : V ∩ frontier S ⊆ frontier (V ∩ S) := by
  intro x hx
  rw [frontier_eq_closure_inter_closure] at hx ⊢
  refine ⟨hV.inter_closure ⟨hx.1, hx.2.1⟩, ?_⟩
  exact closure_mono (by intro y hy hys; exact hy hys.2) hx.2.2

end Foundations.Geometry
