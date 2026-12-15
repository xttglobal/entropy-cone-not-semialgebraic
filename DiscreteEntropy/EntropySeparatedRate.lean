/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.SeparatedMonomials
import DiscreteEntropy.EntropyBoundaryChain
import DiscreteEntropy.EntropyEffectiveRate

/-! A stronger explicit approximation floor from separated evaluations.
The scale recurrence squares; no coefficient bands or height restrictions occur. -/
noncomputable section
open scoped BigOperators
open MvPolynomial Metric Set
namespace DiscreteEntropy.Approximation

theorem separated_polynomial_frontier_value (D : ℕ) (P : MvPolynomial (Fin 2) ℝ)
    (hD : P.totalDegree ≤ D) (hmax : ∃ q ∈ P.support, |P.coeff q| = 1) :
    ∃ z ∈ GMMCone.projection, z ∈ frontier GMMCone.projection ∧
      Separated.margin D/2 ≤ |eval z P| := by
  classical
  obtain ⟨z,hz,hsep⟩ := Separated.exists_boundary_chain D
  obtain ⟨e,he⟩ := Separated.ordered_support P D hD
  have hn : 0 < P.support.card := Finset.card_pos.mpr (by
    obtain ⟨q,hq,_⟩ := hmax
    exact ⟨q,hq⟩)
  have hcount : P.support.card ≤ Separated.count D := support_plane_card P D hD
  have hdeg (i : Fin P.support.card) : (e i).val 0+(e i).val 1 ≤ D :=
    (support_plane_degree P (e i).property).trans hD
  let M (r i : Fin P.support.card) := Separated.monomial (z r.val) (e i).val
  have hM (r i : Fin P.support.card) : Separated.margin D ≤ M r i := by
    obtain ⟨_,_,hbeta,hx,hxy,hy⟩ := hz r.val
    have hb := Separated.beta_le_coordinate D r.val (by omega) (z r.val 0) hbeta
    have hb0 := (Separated.beta_pos D).le
    have hx1 := hxy.trans hy
    calc
      Separated.margin D = Separated.beta D^D := rfl
      _ ≤ z r.val 0^D := by gcongr
      _ ≤ z r.val 0^((e i).val 0+(e i).val 1) :=
        pow_le_pow_of_le_one hx.le hx1 (hdeg i)
      _ = z r.val 0^(e i).val 0*z r.val 0^(e i).val 1 := pow_add _ _ _
      _ ≤ M r i := by dsimp [M,Separated.monomial]; gcongr
  have hcross (r s : Fin P.support.card) (hrs : r < s)
      (i j : Fin P.support.card) (hij : i < j) :
      (2*(P.support.card : ℝ))^2*M r i*M s j ≤ M r j*M s i := by
    have hx := (hz r.val).2.2.2.1
    have hy := hx.trans_le (hz r.val).2.2.2.2.1
    have hwx := (hz s.val).2.2.2.1
    have hwy := hwx.trans_le (hz s.val).2.2.2.2.1
    obtain ⟨hB,hA⟩ := hsep r.val s.val hrs
    have hh := Separated.monomial_cross_ratio D (z r.val) (z s.val)
      hx hy hwx hwy (Separated.gap D) (Separated.gap_bounds D).1 hB hA
      (e i).val (e j).val (hdeg i) (hdeg j) (he i j hij)
    have hK : (2*(P.support.card : ℝ))^2 ≤ Real.exp (Separated.gap D) := by
      rw [Separated.gap,Real.exp_log (by have := Separated.count_pos D; positivity)]
      have hcR : (P.support.card : ℝ) ≤ Separated.count D := by exact_mod_cast hcount
      gcongr
    have hMpos (r i : Fin P.support.card) : 0 < M r i :=
      (Separated.margin_pos D).trans_le (hM r i)
    calc
      _ ≤ Real.exp (Separated.gap D)*M r i*M s j :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hK (hMpos r i).le) (hMpos s j).le
      _ ≤ _ := hh
  have hc : ∃ i : Fin P.support.card, |P.coeff (e i).val| = 1 := by
    obtain ⟨q,hq,hqv⟩ := hmax
    refine ⟨e.symm ⟨q,hq⟩,?_⟩
    simpa only [Equiv.apply_symm_apply] using hqv
  obtain ⟨r,hr⟩ := Separated.matrix_value_lower P.support.card hn M
    (Separated.margin D) (Separated.margin_pos D) hM hcross (fun i => P.coeff (e i).val) hc
  refine ⟨z r.val,(hz r.val).1,(hz r.val).2.1,?_⟩
  have hsum : (∑ i, P.coeff (e i).val*M r i) = eval (z r.val) P := by
    rw [plane_eval_sum]
    dsimp only [M,Separated.monomial]
    calc
      _ = ∑ m : {m // m ∈ P.support},
          P.coeff m.val*(z r.val 0^m.val 0*z r.val 1^m.val 1) := e.sum_comp _
      _ = _ := Finset.sum_coe_sort P.support
        (fun m : Fin 2 →₀ ℕ => P.coeff m*(z r.val 0^m 0*z r.val 1^m 1))
  rwa [hsum] at hr

namespace Separated

def accuracy (D : ℕ) : ℝ := margin D/(128*(Rate.lip D : ℝ))

theorem accuracy_pos (D : ℕ) (hD : 1 ≤ D) : 0 < accuracy D := by
  have hl : (0 : ℝ) < Rate.lip D := by exact_mod_cast Rate.lip_pos D hD
  exact div_pos (margin_pos D) (mul_pos (by norm_num) hl)

theorem accuracy_small (D : ℕ) (hD : 1 ≤ D) : 6*accuracy D < 1 := by
  have hl : (1 : ℝ) ≤ Rate.lip D := by exact_mod_cast Rate.lip_pos D hD
  have hp : (0 : ℝ) < 128*(Rate.lip D : ℝ) := by positivity
  rw [accuracy,← mul_div_assoc]
  apply (div_lt_iff₀ hp).mpr
  have hm := margin_le_one D
  nlinarith only [hl,hm]

theorem accuracy_identity (D : ℕ) (hD : 1 ≤ D) :
    (Rate.lip D : ℝ)*(6*accuracy D) = (3/64 : ℝ)*margin D := by
  have hl : (Rate.lip D : ℝ) ≠ 0 := by exact_mod_cast (Rate.lip_pos D hD).ne'
  rw [accuracy]
  field_simp
  ring

end Separated

theorem separated_frontier_degree_gap (D : ℕ) (hD : 1 ≤ D)
    (E : Set Plane) (hE : IsCompact E) (he : E.Nonempty)
    (hcert : ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ D ∧
      ∀ z ∈ frontier E, eval z P = 0) :
    Separated.accuracy D ≤ hausdorffDist E GMMCone.projection := by
  by_contra hn
  have hn' := lt_of_not_ge hn
  obtain ⟨P,hP,hPD,hvanish⟩ := hcert
  obtain ⟨Q,hQP,hcoeff,hmax,hzero⟩ := exists_coefficient_normalization P hP
  have hQD := hQP.trans hPD
  obtain ⟨z,hz,hfront,hvalue⟩ := separated_polynomial_frontier_value D Q hQD hmax
  have hclose := close_of_hausdorff_lt hE GMMCone.isCompact_projection he projection_nonempty hn'
  obtain ⟨w,hw,hdist⟩ := frontier_near_of_close GMMCone.isCompact_projection.isClosed
    GMMCone.convex_projection hE.isClosed (Separated.accuracy_pos D hD) hclose hfront
  have hzabs : ∀ i, |z i| ≤ 1 := by
    have hb := GMMCone.box_bounds hz
    intro i
    fin_cases i
    · change |z 0| ≤ 1
      rw [abs_of_nonneg hb.1]
      exact hb.2.1
    · change |z 1| ≤ 1
      rw [abs_of_nonneg hb.2.2.1]
      exact hb.2.2.2
  have hwabs : ∀ i, |w i| ≤ 2 := by
    intro i
    have hc : |w i-z i| ≤ dist w z := by simpa only [Real.dist_eq] using dist_le_pi_dist w z i
    have hh := abs_sub_abs_le_abs_sub (w i) (z i)
    have hi := hzabs i
    have hsmall := Separated.accuracy_small D hD
    linarith only [hc,hh,hi,hdist,hsmall]
  have hwzero : eval w Q = 0 := hzero w (hvanish w hw)
  have hLip := normalized_polynomial_lipschitz Q D hQD hcoeff z w
    (fun i => (hzabs i).trans (by norm_num)) hwabs
  rw [hwzero,sub_zero] at hLip
  have hLip' : |eval z Q| ≤ (Rate.lip D : ℝ)*dist z w := by
    simpa only [Rate.lip,Rate.count,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hLip
  have hLpos : (0 : ℝ) < Rate.lip D := by exact_mod_cast Rate.lip_pos D hD
  have hnear := mul_lt_mul_of_pos_left (show dist z w < 6*Separated.accuracy D by
    simpa only [dist_comm] using hdist) hLpos
  have hid := Separated.accuracy_identity D hD
  have ht := Separated.margin_pos D
  nlinarith only [hvalue,hLip',hnear,hid,ht]

theorem separated_format_entropy_gap (s d : ℕ) (E : Set Plane)
    (hE : IsCompact E) (he : E.Nonempty) (hf : HasFormat s d E) :
    Separated.accuracy (max 1 (s*d)) ≤ hausdorffDist E GMMCone.projection := by
  obtain ⟨P,hP,hD,hzero⟩ := hf.frontier_polynomial
  exact separated_frontier_degree_gap (max 1 (s*d)) (le_max_left _ _) E hE he
    ⟨P,hP,hD.trans (le_max_right _ _),hzero⟩

end DiscreteEntropy.Approximation
