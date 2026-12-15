/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.DyadicChebyshev

/-! One polynomial combines finitely many supporting half-spaces, allowing
a prescribed small additive error in each supporting inequality. -/
noncomputable section
open scoped BigOperators Classical
open Set Metric MvPolynomial
namespace DiscreteEntropy.Approximation.Chebyshev
open Polygon

def basePoly (v p : Plane) : MvPolynomial (Fin 2) ℝ :=
  C 1+C (1/16)*halfspacePolynomial v p

theorem eval_base (v p x : Plane) : eval x (basePoly v p)=1+dot v (x-p)/16 := by
  simp [basePoly,eval_halfspace,div_eq_mul_inv,mul_comm]

theorem base_degree (v p : Plane) : (basePoly v p).totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans
  apply max_le
  · simp
  · exact (totalDegree_mul _ _).trans (by simpa using halfspace_degree v p)

def sumPoly {I : Type} [Fintype I] (r : ℕ) (v p : I → Plane) : MvPolynomial (Fin 2) ℝ :=
  (∑ i, (poly r (basePoly (v i) (p i)))^2)-C (Fintype.card I : ℝ)

theorem eval_sum {I : Type} [Fintype I] (r : ℕ) (v p : I → Plane) (x : Plane) :
    eval x (sumPoly r v p) =
      (∑ i, (amp r (1+dot (v i) (x-p i)/16))^2)-(Fintype.card I : ℝ) := by
  simp [sumPoly,eval_poly,eval_base]

theorem sum_degree {I : Type} [Fintype I] (r : ℕ) (v p : I → Plane) :
    (sumPoly r v p).totalDegree ≤ 2^(r+1) := by
  apply (totalDegree_sub _ _).trans
  apply max_le
  · apply totalDegree_finsetSum_le
    intro i _
    apply (totalDegree_pow _ _).trans
    have hp := (poly_degree r (basePoly (v i) (p i))).trans
      (Nat.mul_le_mul_left (2^r) (base_degree (v i) (p i)))
    simp only [mul_one] at hp
    simpa [pow_succ,Nat.mul_comm] using Nat.mul_le_mul_left 2 hp
  · change (C (Fintype.card I : ℝ) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ _
    rw [totalDegree_C]
    exact Nat.zero_le _

theorem sum_nonpos_of_support {I : Type} [Fintype I] (r : ℕ)
    (v p : I → Plane) (x : Plane)
    (hs : ∀ i, -16 ≤ dot (v i) (x-p i) ∧ dot (v i) (x-p i) ≤ 0) :
    eval x (sumPoly r v p) ≤ 0 := by
  rw [eval_sum]
  have hsum : (∑ i, (amp r (1+dot (v i) (x-p i)/16))^2) ≤ ∑ _i : I, (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    have h := amp_interval r (1+dot (v i) (x-p i)/16) (by
      constructor <;> linarith [(hs i).1,(hs i).2])
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1-amp r (1+dot (v i) (x-p i)/16))
      (by linarith : 0 ≤ 1+amp r (1+dot (v i) (x-p i)/16))]
  simpa using hsum

theorem support_of_sum_nonpos {I : Type} [Fintype I] [Nonempty I]
    (q : ℕ) (hq : 1 ≤ q) (v p : I → Plane) (x : Plane)
    (hs : eval x (sumPoly (rise q+height (Fintype.card I)) v p) ≤ 0) :
    ∀ i, dot (v i) (x-p i) ≤ 16*(64*(q : ℝ)^2)⁻¹ := by
  rw [eval_sum] at hs
  intro i
  by_contra hn
  have hbig : 1+(64*(q : ℝ)^2)⁻¹ ≤ 1+dot (v i) (x-p i)/16 := by
    have hh := lt_of_not_ge hn
    linarith
  have hN : 1 ≤ Fintype.card I := Fintype.card_pos
  have ha := amp_exceeds_count q (Fintype.card I) hq hN _ hbig
  have hterm := Finset.single_le_sum
    (fun j (_ : j ∈ (Finset.univ : Finset I)) =>
      sq_nonneg (amp (rise q+height (Fintype.card I)) (1+dot (v j) (x-p j)/16)))
    (Finset.mem_univ i)
  have hNR : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast hN
  nlinarith

theorem one_atom_format (P : MvPolynomial (Fin 2) ℝ) (d : ℕ)
    (hd : P.totalDegree ≤ d) : HasFormat 1 d {x : Plane | eval x P ≤ 0} := by
  refine ⟨Formula.compl (Formula.positive P),?_,by simp [Formula.atoms],?_⟩
  · ext x
    simp [Formula.realize]
  · intro Q hQ
    have he : Q=P := by simpa [Formula.atoms] using hQ
    simpa [he] using hd

/-- The previous nearest-support calculation with additive slack τ. -/
theorem support_error_with_slack (a δ τ : ℝ) (u e d : Plane)
    (ha : 0 ≤ a) (_hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hfar : 2 ≤ a*euclid u) (he : euclid e ≤ δ)
    (hp : dot u d ≤ 0) (hq : dot (a • u+e-d) (u-d) ≤ τ) :
    euclid u ≤ δ^2/4+τ := by
  have hρ := euclid_nonneg u
  have hη := euclid_nonneg e
  have heSq := euclid_sq e
  have hcross := (abs_le.mp (abs_dot_le e u)).1
  have hcross' := mul_le_mul_of_nonneg_right he hρ
  have heSq' := mul_self_le_mul_self hη he
  have hfar' := mul_le_mul_of_nonneg_right hfar hρ
  have hsmall := mul_le_mul_of_nonneg_right hδ1 hρ
  have hsign := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a+1 by linarith) hp
  have hcomplete : -(euclid e^2)/4 ≤ dot d d-dot e d := by
    have h0 := sq_nonneg (d 0-e 0/2)
    have h1 := sq_nonneg (d 1-e 1/2)
    simp only [dot]
    nlinarith only [heSq,h0,h1]
  have hid : dot (a • u+e-d) (u-d) =
      a*euclid u^2+dot e u-(a+1)*dot u d+dot d d-dot e d := by
    rw [euclid_sq]
    simp only [dot,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hid] at hq
  nlinarith only [hcross,hcross',heSq',hfar',hsmall,hsign,hcomplete,hq]

end DiscreteEntropy.Approximation.Chebyshev
