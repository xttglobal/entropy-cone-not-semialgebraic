/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.FullBaseGrid

/-! One polynomial combines finitely many supporting half-spaces, allowing
a prescribed small additive error in each supporting inequality. -/
noncomputable section
open scoped BigOperators Classical
open Set Metric MvPolynomial
namespace DiscreteEntropy.Approximation.FullBase
open Chebyshev

def halfspacePolynomial (v p : Space) : MvPolynomial (Fin 15) ℝ :=
  (∑ i, C (v i)*X i)+C (-dot v p)

theorem eval_halfspace (v p x : Space) :
    eval x (halfspacePolynomial v p)=dot v (x-p) := by
  rw [dot_sub_right]
  simp [halfspacePolynomial,dot,sub_eq_add_neg]

theorem halfspace_degree (v p : Space) : (halfspacePolynomial v p).totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by simp)
  · simp

def basePoly (v p : Space) : MvPolynomial (Fin 15) ℝ :=
  C 1+C (1/128)*halfspacePolynomial v p

theorem eval_base (v p x : Space) : eval x (basePoly v p)=1+dot v (x-p)/128 := by
  simp [basePoly,eval_halfspace,div_eq_mul_inv,mul_comm]

theorem base_degree (v p : Space) : (basePoly v p).totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans
  apply max_le
  · simp
  · exact (totalDegree_mul _ _).trans (by simpa using halfspace_degree v p)

def sumPoly {I : Type} [Fintype I] (r : ℕ) (v p : I → Space) : MvPolynomial (Fin 15) ℝ :=
  (∑ i, (poly r (basePoly (v i) (p i)))^2)-C (Fintype.card I : ℝ)

theorem eval_sum {I : Type} [Fintype I] (r : ℕ) (v p : I → Space) (x : Space) :
    eval x (sumPoly r v p) =
      (∑ i, (amp r (1+dot (v i) (x-p i)/128))^2)-(Fintype.card I : ℝ) := by
  simp [sumPoly,eval_poly,eval_base]

theorem sum_degree {I : Type} [Fintype I] (r : ℕ) (v p : I → Space) :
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
  · change (C (Fintype.card I : ℝ) : MvPolynomial (Fin 15) ℝ).totalDegree ≤ _
    rw [totalDegree_C]
    exact Nat.zero_le _

theorem sum_nonpos_of_support {I : Type} [Fintype I] (r : ℕ)
    (v p : I → Space) (x : Space)
    (hs : ∀ i, -128 ≤ dot (v i) (x-p i) ∧ dot (v i) (x-p i) ≤ 0) :
    eval x (sumPoly r v p) ≤ 0 := by
  rw [eval_sum]
  have hsum : (∑ i, (amp r (1+dot (v i) (x-p i)/128))^2) ≤ ∑ _i : I, (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    have h := amp_interval r (1+dot (v i) (x-p i)/128) (by
      constructor <;> linarith [(hs i).1,(hs i).2])
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1-amp r (1+dot (v i) (x-p i)/128))
      (by linarith : 0 ≤ 1+amp r (1+dot (v i) (x-p i)/128))]
  simpa using hsum

theorem support_of_sum_nonpos {I : Type} [Fintype I] [Nonempty I]
    (q : ℕ) (hq : 1 ≤ q) (v p : I → Space) (x : Space)
    (hs : eval x (sumPoly (rise (2*q)+height (Fintype.card I)) v p) ≤ 0) :
    ∀ i, dot (v i) (x-p i) ≤ 128*(64*(2*(q : ℝ))^2)⁻¹ := by
  rw [eval_sum] at hs
  intro i
  by_contra hn
  have hbig : 1+(64*(2*(q : ℝ))^2)⁻¹ ≤ 1+dot (v i) (x-p i)/128 := by
    have hh := lt_of_not_ge hn
    linarith
  have hN : 1 ≤ Fintype.card I := Fintype.card_pos
  have ha := amp_exceeds_count (2*q) (Fintype.card I) (by omega) hN
    (1+dot (v i) (x-p i)/128)
    (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hbig)
  have hterm := Finset.single_le_sum
    (fun j (_ : j ∈ (Finset.univ : Finset I)) =>
      sq_nonneg (amp (rise (2*q)+height (Fintype.card I)) (1+dot (v j) (x-p j)/128)))
    (Finset.mem_univ i)
  have hNR : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast hN
  nlinarith

def degreeBudget (q : ℕ) : ℕ := 128*q*(Nat.log 2 ((90*q+1)^15)+1)

theorem combined_degree (q : ℕ) (hq : 1 ≤ q) :
    2^(rise (2*q)+height ((90*q+1)^15)+1) ≤ degreeBudget q := by
  have hr := (rise_size (2*q) (by omega)).2
  have hs := (height_size ((90*q+1)^15)).2
  rw [pow_add,pow_add]
  dsimp [degreeBudget]
  nlinarith [Nat.mul_le_mul hr hs]

end DiscreteEntropy.Approximation.FullBase
