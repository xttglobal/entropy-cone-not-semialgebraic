/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.SeparatedManyRows
import DiscreteEntropy.SeparatedMonomials
import DiscreteEntropy.EntropyFactorialChain

/-! One actual entropy frontier point detects every polynomial in a bounded family.
The count and degree budgets remain separate throughout the proof. -/
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
open scoped BigOperators
open MvPolynomial
namespace DiscreteEntropy.Approximation

namespace FactorialRate

def rows (s D : ℕ) : ℕ := (s+1)*Separated.count D
def exponent (s D : ℕ) : ℝ :=
  (heightFactor D : ℝ)*(slope D (rows s D) : ℝ)*((rows s D : ℝ)+1)^2
def beta (s D : ℕ) : ℝ := Real.exp (-exponent s D)
def margin (s D : ℕ) : ℝ := beta s D^D

theorem rows_pos (s D : ℕ) : 0 < rows s D := by
  exact Nat.mul_pos (Nat.succ_pos s) (Separated.count_pos D)
theorem beta_pos (s D : ℕ) : 0 < beta s D := by unfold beta; positivity
theorem beta_le_one (s D : ℕ) : beta s D ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact neg_nonpos.mpr (by unfold exponent; positivity)
theorem margin_pos (s D : ℕ) : 0 < margin s D := pow_pos (beta_pos s D) _
theorem margin_le_one (s D : ℕ) : margin s D ≤ 1 :=
  pow_le_one₀ (beta_pos s D).le (beta_le_one s D)

theorem beta_le_coordinate (s D j : ℕ) (hj : j ≤ rows s D) (x : ℝ)
    (hx : Real.exp (-(heightFactor D : ℝ)*(slope D j : ℝ)*((j : ℝ)+1)^2) ≤ x) :
    beta s D ≤ x := by
  have hs : (slope D j : ℝ) ≤ slope D (rows s D) := by
    exact_mod_cast slope_mono D hj
  have hjR : (j : ℝ)≤rows s D := by exact_mod_cast hj
  have hh : (heightFactor D : ℝ)*(slope D j : ℝ)*((j : ℝ)+1)^2 ≤ exponent s D := by
    unfold exponent
    gcongr
  have he : beta s D ≤ Real.exp (-(heightFactor D : ℝ)*(slope D j : ℝ)*((j : ℝ)+1)^2) := by
    apply Real.exp_le_exp.mpr
    linarith only [hh]
  exact he.trans hx

theorem polynomial_small_rows_card_lt (s D : ℕ) (P : MvPolynomial (Fin 2) ℝ)
    (hD : P.totalDegree ≤ D) (hmax : ∃ q ∈ P.support, |P.coeff q| = 1)
    (z : ℕ → (Fin 2 → ℝ))
    (hz : ∀ j, Real.exp (-(heightFactor D : ℝ)*(slope D j : ℝ)*((j : ℝ)+1)^2) ≤ z j 0 ∧
      0 < z j 0 ∧ z j 0 ≤ z j 1 ∧ z j 1 ≤ 1)
    (hsep : ∀ i j, i < j →
      Separated.gap D ≤ Separated.tilt (z j)-Separated.tilt (z i) ∧
      Separated.gap D ≤ Separated.height (z j)-Separated.height (z i)-
        (D : ℝ)*(Separated.tilt (z j)-Separated.tilt (z i))) :
    (Finset.univ.filter (fun r : Fin (rows s D) =>
      |eval (z r.val) P| < margin s D/2)).card < P.support.card := by
  classical
  obtain ⟨e,he⟩ := Separated.ordered_support P D hD
  have hn : 0 < P.support.card := Finset.card_pos.mpr (by
    obtain ⟨q,hq,_⟩ := hmax
    exact ⟨q,hq⟩)
  have hcount : P.support.card ≤ Separated.count D := support_plane_card P D hD
  have hdeg (i : Fin P.support.card) : (e i).val 0+(e i).val 1 ≤ D :=
    (support_plane_degree P (e i).property).trans hD
  let M (r : Fin (rows s D)) (i : Fin P.support.card) :=
    Separated.monomial (z r.val) (e i).val
  have hM (r : Fin (rows s D)) (i : Fin P.support.card) : margin s D ≤ M r i := by
    obtain ⟨hbeta,hx,hxy,hy⟩ := hz r.val
    have hb := beta_le_coordinate s D r.val r.isLt.le (z r.val 0) hbeta
    have hb0 := (beta_pos s D).le
    have hx1 := hxy.trans hy
    calc
      margin s D = beta s D^D := rfl
      _ ≤ z r.val 0^D := by gcongr
      _ ≤ z r.val 0^((e i).val 0+(e i).val 1) :=
        pow_le_pow_of_le_one hx.le hx1 (hdeg i)
      _ = z r.val 0^(e i).val 0*z r.val 0^(e i).val 1 := pow_add _ _ _
      _ ≤ M r i := by dsimp [M,Separated.monomial]; gcongr
  have hcross (r t : Fin (rows s D)) (hrt : r < t)
      (i j : Fin P.support.card) (hij : i < j) :
      (2*(P.support.card : ℝ))^2*M r i*M t j ≤ M r j*M t i := by
    have hx := (hz r.val).2.1
    have hy := hx.trans_le (hz r.val).2.2.1
    have htx := (hz t.val).2.1
    have hty := htx.trans_le (hz t.val).2.2.1
    obtain ⟨hB,hA⟩ := hsep r.val t.val hrt
    have hh := Separated.monomial_cross_ratio D (z r.val) (z t.val)
      hx hy htx hty (Separated.gap D) (Separated.gap_bounds D).1 hB hA
      (e i).val (e j).val (hdeg i) (hdeg j) (he i j hij)
    have hK : (2*(P.support.card : ℝ))^2 ≤ Real.exp (Separated.gap D) := by
      rw [Separated.gap,Real.exp_log (by have := Separated.count_pos D; positivity)]
      have hcR : (P.support.card : ℝ) ≤ Separated.count D := by exact_mod_cast hcount
      gcongr
    have hMpos (r : Fin (rows s D)) (i : Fin P.support.card) : 0 < M r i :=
      (margin_pos s D).trans_le (hM r i)
    calc
      _ ≤ Real.exp (Separated.gap D)*M r i*M t j :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hK (hMpos r i).le) (hMpos t j).le
      _ ≤ _ := hh
  have hc : ∃ i : Fin P.support.card, |P.coeff (e i).val| = 1 := by
    obtain ⟨q,hq,hqv⟩ := hmax
    refine ⟨e.symm ⟨q,hq⟩,?_⟩
    simpa only [Equiv.apply_symm_apply] using hqv
  have hsum (r : Fin (rows s D)) : (∑ i, P.coeff (e i).val*M r i) = eval (z r.val) P := by
    rw [plane_eval_sum]
    dsimp only [M,Separated.monomial]
    calc
      _ = ∑ m : {m // m ∈ P.support},
          P.coeff m.val*(z r.val 0^m.val 0*z r.val 1^m.val 1) := e.sum_comp _
      _ = _ := Finset.sum_coe_sort P.support
        (fun m : Fin 2 →₀ ℕ => P.coeff m*(z r.val 0^m 0*z r.val 1^m 1))
  have hh := Separated.matrix_small_rows_card_lt (rows s D) P.support.card hn M
    (margin s D) (margin_pos s D) hM hcross (fun i => P.coeff (e i).val) hc
  simpa only [hsum] using hh

end FactorialRate

theorem localized_family_polynomial_frontier_value {I : Type*} [Fintype I]
    (s D : ℕ) (hcard : Fintype.card I ≤ s) (P : I → MvPolynomial (Fin 2) ℝ)
    (hD : ∀ i, (P i).totalDegree ≤ D)
    (hmax : ∀ i, ∃ q ∈ (P i).support, |(P i).coeff q| = 1) :
    ∃ z ∈ GMMCone.projection, z ∈ frontier GMMCone.projection ∧
      0<z 1 ∧ ∀ i, FactorialRate.margin s D/2 ≤ |eval z (P i)| := by
  classical
  obtain ⟨z,hz,hsep⟩ := FactorialRate.exists_boundary_chain D
  have hcoord (j : ℕ) :
      Real.exp (-(FactorialRate.heightFactor D : ℝ)*(FactorialRate.slope D j : ℝ)*((j : ℝ)+1)^2) ≤ z j 0 ∧
      0<z j 0 ∧ z j 0≤z j 1 ∧ z j 1≤1 := by
    have hx := (hz j).2.2.1
    refine ⟨?_,hx,(hz j).2.2.2.1,(hz j).2.2.2.2.1⟩
    rw [← Real.exp_log hx]
    apply Real.exp_le_exp.mpr
    have hh := (hz j).2.2.2.2.2
    dsimp [Separated.height] at hh
    linarith only [hh]
  let B (i : I) := Finset.univ.filter (fun r : Fin (FactorialRate.rows s D) =>
    |eval (z r.val) (P i)| < FactorialRate.margin s D/2)
  have hB (i : I) : (B i).card ≤ Separated.count D :=
    (FactorialRate.polynomial_small_rows_card_lt s D (P i) (hD i) (hmax i) z
      hcoord hsep).le.trans (support_plane_card (P i) D (hD i))
  have hm : Fintype.card I*Separated.count D < FactorialRate.rows s D := by
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hcard) (Separated.count_pos D)
  obtain ⟨r,hr⟩ := Separated.exists_row_outside_family (FactorialRate.rows s D)
    (Separated.count D) B hB hm
  refine ⟨z r.val,(hz r.val).1,(hz r.val).2.1,
    (hz r.val).2.2.1.trans_le (hz r.val).2.2.2.1,fun i => le_of_not_gt ?_⟩
  intro hi
  exact hr i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)

end DiscreteEntropy.Approximation
