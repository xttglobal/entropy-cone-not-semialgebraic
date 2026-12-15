/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Tactic

/-! Finite sign sampling for the real projection theorem.
These results are about literal real polynomials and their real roots.
No semialgebraic projection or root-sign oracle is assumed. -/
namespace SPLP.RealElimination
noncomputable section
open scoped Classical
open Set Polynomial
variable {ι : Type*} [Fintype ι]

/-- Remove identically zero members before taking the product. Repeated
polynomials and a wholly zero or empty family are allowed. -/
def familyProduct (p : ι → ℝ[X]) : ℝ[X] :=
  ∏ i ∈ Finset.univ.filter (fun i => p i ≠ 0), p i

theorem familyProduct_ne_zero (p : ι → ℝ[X]) : familyProduct p ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact (Finset.mem_filter.mp hi).2

theorem member_eval_ne_zero {p : ι → ℝ[X]} {x : ℝ}
    (hx : (familyProduct p).eval x ≠ 0) {i : ι} (hi : p i ≠ 0) : (p i).eval x ≠ 0 := by
  have hp : (∏ j ∈ Finset.univ.filter (fun j => p j ≠ 0), (p j).eval x) ≠ 0 := by
    simpa only [familyProduct, eval_prod] using hx
  exact Finset.prod_ne_zero_iff.mp hp i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)

theorem sign_constant_on {C : Set ℝ} (hC : IsPreconnected C) (p : ℝ[X])
    (hzero : ∀ x ∈ C, p.eval x ≠ 0) {x y : ℝ} (hx : x ∈ C) (hy : y ∈ C) :
    SignType.sign (p.eval x) = SignType.sign (p.eval y) := by
  apply hC.constant (f := fun t => SignType.sign (p.eval t)) ?_ hx hy
  intro t ht
  have hc : ContinuousAt (fun s : ℝ => SignType.sign (p.eval s)) t :=
    ContinuousAt.comp (f := fun s : ℝ => p.eval s) (x := t)
      (continuousAt_sign_of_ne_zero (hzero t ht)) p.continuous.continuousAt
  exact hc.continuousWithinAt

theorem family_signs_constant_on {C : Set ℝ} (hC : IsPreconnected C)
    (p : ι → ℝ[X]) (hzero : ∀ x ∈ C, (familyProduct p).eval x ≠ 0)
    {x y : ℝ} (hx : x ∈ C) (hy : y ∈ C) (i : ι) :
    SignType.sign ((p i).eval x) = SignType.sign ((p i).eval y) := by
  by_cases hi : p i = 0
  · simp [hi]
  · exact sign_constant_on hC (p i) (fun t ht => member_eval_ne_zero (hzero t ht) hi) hx hy

def rootRadius (p : ℝ[X]) : ℝ := p.cauchyBound

theorem root_between_radius {p : ℝ[X]} (hp : p ≠ 0) {x : ℝ} (hx : p.eval x = 0) :
    -rootRadius p < x ∧ x < rootRadius p := by
  have h := Polynomial.IsRoot.norm_lt_cauchyBound hp (show p.IsRoot x from hx)
  have h' : ‖x‖ < (p.cauchyBound : ℝ) := by exact_mod_cast h
  apply abs_lt.mp
  simpa only [Real.norm_eq_abs, rootRadius] using h'

/-- Every gap between roots containing x has adjacent root endpoints.
The endpoints are selected from the finite root multiset, with no
root-ordering algorithm or quantifier-elimination premise. -/
theorem surrounding_roots {p : ℝ[X]} (hp : p ≠ 0) {x : ℝ} (hx : p.eval x ≠ 0)
    (hleft : ∃ a, p.eval a = 0 ∧ a < x) (hright : ∃ b, p.eval b = 0 ∧ x < b) :
    ∃ a b, p.eval a = 0 ∧ p.eval b = 0 ∧ a < x ∧ x < b ∧
      ∀ t ∈ Ioo a b, p.eval t ≠ 0 := by
  let L := p.roots.toFinset.filter (fun a => a < x)
  let U := p.roots.toFinset.filter (fun b => x < b)
  have hL : L.Nonempty := by
    obtain ⟨a, ha, hax⟩ := hleft
    exact ⟨a, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hp).mpr ha), hax⟩⟩
  have hU : U.Nonempty := by
    obtain ⟨b, hb, hxb⟩ := hright
    exact ⟨b, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hb), hxb⟩⟩
  obtain ⟨a, ha, hmax⟩ := L.exists_max_image id hL
  obtain ⟨b, hb, hmin⟩ := U.exists_min_image id hU
  obtain ⟨haroot, hax⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbroot, hxb⟩ := Finset.mem_filter.mp hb
  refine ⟨a, b, (mem_roots hp).mp (Multiset.mem_toFinset.mp haroot),
    (mem_roots hp).mp (Multiset.mem_toFinset.mp hbroot), hax, hxb, ?_⟩
  intro t ht hroot
  have htroot : t ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hroot)
  rcases lt_trichotomy t x with htx | rfl | hxt
  · have h := hmax t (Finset.mem_filter.mpr ⟨htroot, htx⟩)
    exact (not_le_of_gt ht.1) h
  · exact hx hroot
  · have h := hmin t (Finset.mem_filter.mpr ⟨htroot, hxt⟩)
    exact (not_le_of_gt ht.2) h

theorem derivative_ne_zero_of_root {p : ℝ[X]} (hp : p ≠ 0) {a : ℝ}
    (ha : p.eval a = 0) : p.derivative ≠ 0 := by
  intro hderiv
  have he := eq_C_of_derivative_eq_zero hderiv
  have heval := congrArg (fun q : ℝ[X] => q.eval a) he
  rw [eval_C] at heval
  have hc : p.coeff 0 = 0 := heval.symm.trans ha
  exact hp (he.trans (by rw [hc, C_0]))

end
end SPLP.RealElimination
