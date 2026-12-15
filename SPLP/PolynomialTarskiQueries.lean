/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.PolynomialSignSampling
import Mathlib.Data.Sign.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite sign determination from Tarski queries. The query is the
literal sum of signs at distinct real roots; computing these queries
from polynomial coefficients is treated separately. -/
namespace SPLP.RealElimination
noncomputable section
open scoped Classical
open Polynomial
variable {ι : Type*} [Fintype ι]

def rationalSign : ℝ →*₀ ℚ := SignType.castHom.comp signHom

def tarskiQuery (H Q : ℝ[X]) : ℚ :=
  ∑ x ∈ H.roots.toFinset, rationalSign (Q.eval x)

def selectorCoeff : SignType → Fin 3 → ℚ
  | .zero => ![1, 0, -1]
  | .pos => ![0, 1 / 2, 1 / 2]
  | .neg => ![0, -(1 / 2), 1 / 2]

theorem selector_identity (σ z : SignType) :
    (∑ e : Fin 3, selectorCoeff σ e * (z : ℚ) ^ e.val) = if z = σ then 1 else 0 := by
  cases σ <;> cases z <;> norm_num [selectorCoeff, Fin.sum_univ_succ, SignType.cast] <;> decide

def exponentPolynomial (p : ι → ℝ[X]) (e : ι → Fin 3) : ℝ[X] :=
  ∏ i, (p i) ^ (e i).val

theorem sign_exponentPolynomial (p : ι → ℝ[X]) (e : ι → Fin 3) (x : ℝ) :
    rationalSign ((exponentPolynomial p e).eval x) =
      ∏ i, (SignType.sign ((p i).eval x) : ℚ) ^ (e i).val := by
  simp only [exponentPolynomial, eval_prod, eval_pow, map_prod, map_pow]
  rfl

theorem pattern_indicator (σ z : ι → SignType) :
    (if z = σ then (1 : ℚ) else 0) =
      ∑ e : ι → Fin 3, (∏ i, selectorCoeff (σ i) (e i)) * ∏ i, (z i : ℚ) ^ (e i).val := by
  have hprod : (∏ i, if z i = σ i then (1 : ℚ) else 0) = if z = σ then 1 else 0 := by
    by_cases he : z = σ
    · simp [he]
    · have hne : ∃ i, z i ≠ σ i := by
        by_contra h
        apply he
        funext i
        exact not_ne_iff.mp (fun hn => h ⟨i, hn⟩)
      obtain ⟨i, hi⟩ := hne
      rw [if_neg he]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  calc
    _ = ∏ i, if z i = σ i then (1 : ℚ) else 0 := hprod.symm
    _ = ∏ i, ∑ e : Fin 3, selectorCoeff (σ i) e * (z i : ℚ) ^ e.val := by
      simp_rw [selector_identity]
    _ = ∑ e : ι → Fin 3, ∏ i, selectorCoeff (σ i) (e i) * (z i : ℚ) ^ (e i).val :=
      Fintype.prod_sum _
    _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.prod_mul_distrib)

def patternCount (H : ℝ[X]) (p : ι → ℝ[X]) (σ : ι → SignType) : ℕ :=
  (H.roots.toFinset.filter (fun x => ∀ i, SignType.sign ((p i).eval x) = σ i)).card

theorem patternCount_eq_queries (H : ℝ[X]) (p : ι → ℝ[X]) (σ : ι → SignType) :
    (patternCount H p σ : ℚ) =
      ∑ e : ι → Fin 3, (∏ i, selectorCoeff (σ i) (e i)) * tarskiQuery H (exponentPolynomial p e) := by
  have hc : (patternCount H p σ : ℚ) =
      ∑ x ∈ H.roots.toFinset, if (fun i => SignType.sign ((p i).eval x)) = σ then (1 : ℚ) else 0 := by
    simp only [patternCount, funext_iff, Finset.sum_boole]
  rw [hc]
  simp_rw [pattern_indicator]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  exact (sign_exponentPolynomial p e x).symm

theorem exists_root_pattern_iff_count_pos {H : ℝ[X]} (hH : H ≠ 0)
    (p : ι → ℝ[X]) (σ : ι → SignType) :
    (∃ x : ℝ, H.eval x = 0 ∧ ∀ i, SignType.sign ((p i).eval x) = σ i) ↔
      0 < patternCount H p σ := by
  simp [patternCount, Finset.card_pos, Finset.Nonempty, Finset.mem_filter, Multiset.mem_toFinset,
    mem_roots hH, Polynomial.IsRoot]

/-- Root-sign feasibility is decided by a finite linear combination of
the literal queries. No root multiplicity or general-position premise. -/
theorem exists_root_pattern_iff_query_positive {H : ℝ[X]} (hH : H ≠ 0)
    (p : ι → ℝ[X]) (σ : ι → SignType) :
    (∃ x : ℝ, H.eval x = 0 ∧ ∀ i, SignType.sign ((p i).eval x) = σ i) ↔
      0 < ∑ e : ι → Fin 3, (∏ i, selectorCoeff (σ i) (e i)) * tarskiQuery H (exponentPolynomial p e) := by
  rw [← patternCount_eq_queries]
  exact (exists_root_pattern_iff_count_pos hH p σ).trans Nat.cast_pos.symm

/-- The complete witness reduction for an arbitrary predicate on finitely
many polynomial signs. The projection argument also needs coefficient-based
evaluation of the finitely many displayed Tarski queries, treated separately. -/
theorem exists_sign_condition_iff_queries (p : ι → ℝ[X]) (Φ : (ι → SignType) → Prop) :
    (∃ x : ℝ, Φ (fun i => SignType.sign ((p i).eval x))) ↔
      ∃ σ : ι → SignType, Φ σ ∧
        0 < ∑ e : ι → Fin 3, (∏ i, selectorCoeff (σ i) (e i)) *
          tarskiQuery (samplingPolynomial (familyProduct p)) (exponentPolynomial p e) := by
  obtain ⟨hH, hreduce⟩ := exists_sign_condition_iff_roots p Φ
  rw [hreduce]
  constructor
  · rintro ⟨x, hx, hΦ⟩
    refine ⟨fun i => SignType.sign ((p i).eval x), hΦ, ?_⟩
    exact (exists_root_pattern_iff_query_positive hH p _).mp ⟨x, hx, fun _ => rfl⟩
  · rintro ⟨σ, hΦ, hpositive⟩
    obtain ⟨x, hx, hsign⟩ := (exists_root_pattern_iff_query_positive hH p σ).mpr hpositive
    refine ⟨x, hx, ?_⟩
    rw [funext hsign]
    exact hΦ

end
end SPLP.RealElimination
