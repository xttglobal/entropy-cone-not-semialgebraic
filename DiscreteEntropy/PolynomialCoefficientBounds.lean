/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.AlgebraicApproximation
import DiscreteEntropy.EffectivePolynomialGap
import Mathlib.Algebra.Order.Ring.Abs

/-! Coefficient normalization, counting and explicit evaluation bounds.
All polynomial coefficients are arbitrary real numbers. -/
noncomputable section
open scoped BigOperators
open MvPolynomial
namespace DiscreteEntropy.Approximation

theorem support_plane_degree (P : MvPolynomial (Fin 2) ℝ)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) : m 0+m 1 ≤ P.totalDegree := by
  have hh := le_totalDegree hm
  simpa [Finsupp.sum_fintype,Fin.sum_univ_two] using hh

theorem support_plane_card (P : MvPolynomial (Fin 2) ℝ) (D : ℕ)
    (hD : P.totalDegree ≤ D) : P.support.card ≤ (D+1)^2 := by
  classical
  let f : {m // m ∈ P.support} → Fin (D+1) × Fin (D+1) := fun m =>
    (⟨m.val 0,by have := (support_plane_degree P m.property).trans hD; omega⟩,
     ⟨m.val 1,by have := (support_plane_degree P m.property).trans hD; omega⟩)
  have hf : Function.Injective f := by
    intro m q h
    have h0 : m.val 0 = q.val 0 := congrArg (fun z => z.1.val) h
    have h1 : m.val 1 = q.val 1 := congrArg (fun z => z.2.val) h
    apply Subtype.ext
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hh := Fintype.card_le_of_injective f hf
  simpa [pow_two] using hh

theorem exists_coefficient_normalization (P : MvPolynomial (Fin 2) ℝ) (hP : P ≠ 0) :
    ∃ Q : MvPolynomial (Fin 2) ℝ,
      Q.totalDegree ≤ P.totalDegree ∧
      (∀ q, |Q.coeff q| ≤ 1) ∧
      (∃ q ∈ Q.support, |Q.coeff q| = 1) ∧
      ∀ z : Plane, eval z P = 0 → eval z Q = 0 := by
  classical
  obtain ⟨m,hm,hmax⟩ := P.support.exists_max_image (fun q => |P.coeff q|)
    (support_nonempty.mpr hP)
  have hc : 0 < |P.coeff m| := abs_pos.mpr (mem_support_iff.mp hm)
  let Q := |P.coeff m|⁻¹ • P
  have hcoeff (q) : |Q.coeff q| = |P.coeff m|⁻¹*|P.coeff q| := by
    simp [Q,abs_mul,abs_inv]
  refine ⟨Q,totalDegree_smul_le _ _,?_,?_,?_⟩
  · intro q
    rw [hcoeff]
    by_cases hq : q ∈ P.support
    · calc
        _ ≤ |P.coeff m|⁻¹*|P.coeff m| :=
          mul_le_mul_of_nonneg_left (hmax q hq) (inv_nonneg.mpr hc.le)
        _ = 1 := inv_mul_cancel₀ hc.ne'
    · have hz : P.coeff q = 0 := by simpa only [mem_support_iff,not_not] using hq
      simp [hz]
  · refine ⟨m,?_,?_⟩
    · simpa [Q,support_smul_eq (inv_ne_zero hc.ne')] using hm
    · rw [hcoeff,inv_mul_cancel₀ hc.ne']
  · intro z hz
    simp [Q,hz]

theorem plane_eval_sum (P : MvPolynomial (Fin 2) ℝ) (z : Plane) :
    eval z P = ∑ q ∈ P.support, P.coeff q*(z 0^q 0*z 1^q 1) := by
  have he : ![z 0,z 1] = z := by ext i; fin_cases i <;> rfl
  simpa only [he] using eval_plane_polynomial P (z 0) (z 1)

theorem power_difference_bound (a b δ : ℝ) (ha : |a| ≤ 2) (hb : |b| ≤ 2)
    (hδ : |a-b| ≤ δ) (n : ℕ) : |a^n-b^n| ≤ δ*n*2^n := by
  have hd : 0 ≤ δ := (abs_nonneg _).trans hδ
  calc
    _ ≤ |a-b| * n*(max |a| |b|)^(n-1) := abs_pow_sub_pow_le ..
    _ ≤ δ*n*(2 : ℝ)^(n-1) := by gcongr; exact max_le ha hb
    _ ≤ δ*n*2^n := by gcongr <;> norm_num <;> omega

theorem plane_monomial_lipschitz (z w : Plane)
    (hz : ∀ i, |z i| ≤ 2) (hw : ∀ i, |w i| ≤ 2)
    (a b D : ℕ) (hD : a+b ≤ D) :
    |z 0^a*z 1^b-w 0^a*w 1^b| ≤ (D : ℝ)*2^D*dist z w := by
  let δ := dist z w
  have hd : 0 ≤ δ := dist_nonneg
  have hcoord (i : Fin 2) : |z i-w i| ≤ δ := by
    simpa only [Real.dist_eq] using dist_le_pi_dist z w i
  have ha := power_difference_bound (z 0) (w 0) δ (hz 0) (hw 0) (hcoord 0) a
  have hb := power_difference_bound (z 1) (w 1) δ (hz 1) (hw 1) (hcoord 1) b
  have hzpow : |z 1^b| ≤ (2 : ℝ)^b := by rw [abs_pow]; gcongr; exact hz 1
  have hwpow : |w 0^a| ≤ (2 : ℝ)^a := by rw [abs_pow]; gcongr; exact hw 0
  have hsum : |z 0^a*z 1^b-w 0^a*w 1^b| ≤
      (δ*a*2^a)*2^b+2^a*(δ*b*2^b) := by
    calc
      _ = |(z 0^a-w 0^a)*z 1^b+w 0^a*(z 1^b-w 1^b)| := by congr 1; ring
      _ ≤ |(z 0^a-w 0^a)*z 1^b|+|w 0^a*(z 1^b-w 1^b)| := abs_add_le _ _
      _ = |z 0^a-w 0^a| * |z 1^b|+|w 0^a| * |z 1^b-w 1^b| := by rw [abs_mul,abs_mul]
      _ ≤ _ := add_le_add (mul_le_mul ha hzpow (abs_nonneg _) (by positivity))
        (mul_le_mul hwpow hb (abs_nonneg _) (by positivity))
  calc
    _ ≤ (δ*a*2^a)*2^b+2^a*(δ*b*2^b) := hsum
    _ = ((a+b : ℕ) : ℝ)*2^(a+b)*δ := by rw [pow_add]; push_cast; ring
    _ ≤ (D : ℝ)*2^D*δ := by gcongr <;> norm_num <;> exact_mod_cast hD

theorem normalized_polynomial_lipschitz
    (P : MvPolynomial (Fin 2) ℝ) (D : ℕ) (hD : P.totalDegree ≤ D)
    (hc : ∀ q, |P.coeff q| ≤ 1) (z w : Plane)
    (hz : ∀ i, |z i| ≤ 2) (hw : ∀ i, |w i| ≤ 2) :
    |eval z P-eval w P| ≤ (((D+1)^2*D : ℕ) : ℝ)*2^D*dist z w := by
  classical
  rw [plane_eval_sum,plane_eval_sum,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ q ∈ P.support, |P.coeff q*(z 0^q 0*z 1^q 1)-
        P.coeff q*(w 0^q 0*w 1^q 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ P.support, (D : ℝ)*2^D*dist z w := by
      apply Finset.sum_le_sum
      intro q hq
      rw [← mul_sub,abs_mul]
      have hh := plane_monomial_lipschitz z w hz hw (q 0) (q 1) D
        ((support_plane_degree P hq).trans hD)
      simpa only [one_mul] using mul_le_mul (hc q) hh (abs_nonneg _) zero_le_one
    _ = (P.support.card : ℝ)*((D : ℝ)*2^D*dist z w) := by simp
    _ ≤ (((D+1)^2 : ℕ) : ℝ)*((D : ℝ)*2^D*dist z w) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast support_plane_card P D hD
    _ = _ := by push_cast; ring

end DiscreteEntropy.Approximation
