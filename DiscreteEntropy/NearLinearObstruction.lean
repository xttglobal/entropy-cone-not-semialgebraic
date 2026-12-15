/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Entropy.SemialgebraicProjectionProof
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial

/-! An elementary polynomial obstruction for near-linear frontier growth.
The geometric hypotheses remain explicit; no discrete decoder estimate is
assumed proved. The argument uses finite monomial order, not Puiseux theory. -/

noncomputable section
open scoped BigOperators
namespace DiscreteEntropy

theorem monomial_le_of_exponent_order {x y : ℝ} (hx : 0 < x)
    (hxy : x ≤ y) (hy : y ≤ 1) {i j a b : ℕ}
    (hi : a ≤ i) (ht : a + b ≤ i + j) :
    x ^ i * y ^ j ≤ x ^ a * y ^ b := by
  have hy0 : 0 < y := hx.trans_le hxy
  have hq0 : 0 ≤ x / y := div_nonneg hx.le hy0.le
  have hq1 : x / y ≤ 1 := (div_le_one hy0).2 hxy
  have hid (u v : ℕ) : (x / y) ^ u * y ^ (u + v) = x ^ u * y ^ v := by
    rw [div_pow, pow_add]
    field_simp
  rw [← hid i j, ← hid a b]
  exact mul_le_mul (pow_le_pow_of_le_one hq0 hq1 hi)
    (pow_le_pow_of_le_one hy0.le hy ht)
    (pow_nonneg hy0.le _) (pow_nonneg hq0 _)

/-- Lowest total degree, breaking ties by the lowest x exponent. -/
theorem exists_leading_plane_monomial
    (s : Finset (Fin 2 →₀ ℕ)) (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ q ∈ s,
      m 0 + m 1 ≤ q 0 + q 1 ∧
      (q ≠ m → m 0 < q 0 ∨ m 0 + m 1 < q 0 + q 1) := by
  obtain ⟨d, hd, hdeg⟩ := s.exists_min_image (fun q => q 0 + q 1) hs
  let t := s.filter (fun q => q 0 + q 1 = d 0 + d 1)
  have ht : t.Nonempty := ⟨d, Finset.mem_filter.mpr ⟨hd, rfl⟩⟩
  obtain ⟨m, hm, hmin⟩ := t.exists_min_image (fun q => q 0) ht
  have hms := (Finset.mem_filter.mp hm).1
  have hmd := (Finset.mem_filter.mp hm).2
  refine ⟨m, hms, ?_⟩
  intro q hq
  have hdq := hdeg q hq
  refine ⟨by omega, ?_⟩
  intro hne
  by_cases hlt : m 0 < q 0
  · exact Or.inl hlt
  · right
    by_contra hn
    have he : q 0 + q 1 = d 0 + d 1 := by omega
    have hqt : q ∈ t := Finset.mem_filter.mpr ⟨hq, he⟩
    have hi := hmin q hqt
    have h0 : q 0 = m 0 := by omega
    have h1 : q 1 = m 1 := by omega
    apply hne
    ext z
    fin_cases z
    · exact h0
    · exact h1

theorem weighted_plane_monomial_le {x y : ℝ} (hx : 0 < x)
    (hxy : x ≤ y) (hy : y ≤ 1) (i j a b : ℕ)
    (hdegree : a + b ≤ i + j)
    (horder : a < i ∨ a + b < i + j) :
    (x ^ i * y ^ j) * (x ^ a * y) ≤
      (x ^ a * y ^ b) * (x ^ (a + 1) + y ^ (a + 2)) := by
  have hx0 := hx.le
  have hy0 : 0 ≤ y := hx.le.trans hxy
  have hL : 0 ≤ x ^ a * y ^ b := mul_nonneg (pow_nonneg hx0 _) (pow_nonneg hy0 _)
  by_cases hi : a < i
  · have hm := monomial_le_of_exponent_order hx hxy hy
      (i := i + a) (j := j + 1) (a := a + (a + 1)) (b := b)
      (by omega) (by omega)
    have he : (x ^ i * y ^ j) * (x ^ a * y) ≤
        (x ^ a * y ^ b) * x ^ (a + 1) := by
      simpa only [pow_add, pow_one, mul_assoc, mul_left_comm, mul_comm] using hm
    exact he.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hy0 _)) hL)
  · have hd : a + b < i + j := horder.resolve_left hi
    have hm := monomial_le_of_exponent_order hx hxy hy
      (i := i + a) (j := j + 1) (a := a) (b := b + (a + 2))
      (by omega) (by omega)
    have he : (x ^ i * y ^ j) * (x ^ a * y) ≤
        (x ^ a * y ^ b) * y ^ (a + 2) := by
      simpa only [pow_add, pow_one, mul_assoc, mul_left_comm, mul_comm] using hm
    exact he.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg hx0 _)) hL)

theorem eval_plane_polynomial (P : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    MvPolynomial.eval ![x, y] P =
      ∑ q ∈ P.support, P.coeff q * (x ^ q 0 * y ^ q 1) := by
  rw [MvPolynomial.eval_eq']
  simp [Fin.prod_univ_two]

/-- A fixed polynomial only needs one integer-power bound to force a linear
bound on its positive roots near the diagonal sector. -/
theorem polynomial_root_linear_bound (P : MvPolynomial (Fin 2) ℝ) (hP : P ≠ 0) :
    ∃ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x y K : ℝ,
      0 < x → x ≤ y → y ≤ 1 →
      MvPolynomial.eval ![x, y] P = 0 →
      y ^ (n + 2) ≤ K * x ^ (n + 1) → y ≤ C * (1 + K) * x := by
  obtain ⟨m, hm, hmin⟩ := exists_leading_plane_monomial P.support
    (MvPolynomial.support_nonempty.mpr hP)
  let S : ℝ := ∑ q ∈ P.support.erase m, |P.coeff q|
  have hS : 0 ≤ S := Finset.sum_nonneg (fun q _ => abs_nonneg _)
  have hc : 0 < |P.coeff m| := abs_pos.mpr (MvPolynomial.mem_support_iff.mp hm)
  refine ⟨m 0, S / |P.coeff m|, div_nonneg hS hc.le, ?_⟩
  intro x y K hx hxy hy hzero hpower
  have hy0 : 0 < y := hx.trans_le hxy
  have hmon (q : Fin 2 →₀ ℕ) : 0 ≤ x ^ q 0 * y ^ q 1 :=
    mul_nonneg (pow_nonneg hx.le _) (pow_nonneg hy0.le _)
  have hL : 0 < x ^ m 0 * y ^ m 1 := mul_pos (pow_pos hx _) (pow_pos hy0 _)
  have hz : (∑ q ∈ P.support.erase m, P.coeff q * (x ^ q 0 * y ^ q 1)) +
      P.coeff m * (x ^ m 0 * y ^ m 1) = 0 := by
    rw [Finset.sum_erase_add _ _ hm]
    rwa [← eval_plane_polynomial]
  have hz' : P.coeff m * (x ^ m 0 * y ^ m 1) =
      -(∑ q ∈ P.support.erase m, P.coeff q * (x ^ q 0 * y ^ q 1)) := by linarith
  have htri : |P.coeff m| * (x ^ m 0 * y ^ m 1) ≤
      ∑ q ∈ P.support.erase m, |P.coeff q| * (x ^ q 0 * y ^ q 1) := by
    calc
      _ = |∑ q ∈ P.support.erase m, P.coeff q * (x ^ q 0 * y ^ q 1)| := by
        have he := congrArg abs hz'
        simpa only [abs_mul, abs_neg, abs_of_nonneg (hmon m)] using he
      _ ≤ ∑ q ∈ P.support.erase m, |P.coeff q * (x ^ q 0 * y ^ q 1)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro q _
        rw [abs_mul, abs_of_nonneg (hmon q)]
  have hW : 0 ≤ x ^ m 0 * y := mul_nonneg (pow_nonneg hx.le _) hy0.le
  have hw : (|P.coeff m| * (x ^ m 0 * y ^ m 1)) * (x ^ m 0 * y) ≤
      S * ((x ^ m 0 * y ^ m 1) * (x ^ (m 0 + 1) + y ^ (m 0 + 2))) := by
    calc
      _ ≤ (∑ q ∈ P.support.erase m, |P.coeff q| * (x ^ q 0 * y ^ q 1)) *
          (x ^ m 0 * y) := mul_le_mul_of_nonneg_right htri hW
      _ = ∑ q ∈ P.support.erase m, |P.coeff q| *
          ((x ^ q 0 * y ^ q 1) * (x ^ m 0 * y)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro q _
        ring
      _ ≤ ∑ q ∈ P.support.erase m, |P.coeff q| *
          ((x ^ m 0 * y ^ m 1) * (x ^ (m 0 + 1) + y ^ (m 0 + 2))) := by
        apply Finset.sum_le_sum
        intro q hq
        have hqs := Finset.mem_of_mem_erase hq
        have hne := (Finset.mem_erase.mp hq).1
        exact mul_le_mul_of_nonneg_left
          (weighted_plane_monomial_le hx hxy hy (q 0) (q 1) (m 0) (m 1)
            (hmin q hqs).1 ((hmin q hqs).2 hne)) (abs_nonneg _)
      _ = _ := by rw [← Finset.sum_mul]
  have hw' : |P.coeff m| * (x ^ m 0 * y) ≤
      S * (x ^ (m 0 + 1) + y ^ (m 0 + 2)) := by
    apply (mul_le_mul_iff_right₀ hL).mp
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hw
  have ht : x ^ (m 0 + 1) + y ^ (m 0 + 2) ≤ (1 + K) * x ^ (m 0 + 1) := by
    nlinarith
  have hf := hw'.trans (mul_le_mul_of_nonneg_left ht hS)
  have hlin : y * |P.coeff m| ≤ S * (1 + K) * x := by
    apply (mul_le_mul_iff_right₀ (pow_pos hx (m 0))).mp
    simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hf
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact (le_div_iff₀ hc).2 hlin

/-- Arbitrarily steep frontier ratios together with all near-linear integer
power bounds contradict semialgebraicity over arbitrary real coefficients. -/
theorem not_semialgebraic_of_near_linear_frontier {S : Set (Fin 2 → ℝ)}
    (hupper : ∀ n : ℕ, ∃ K δ : ℝ, 0 < δ ∧
      ∀ z ∈ frontier S, 0 < z 0 → z 0 < δ → z 0 ≤ z 1 → z 1 ≤ 1 →
        z 1 ^ (n + 2) ≤ K * z 0 ^ (n + 1))
    (hlower : ∀ L δ : ℝ, 0 < δ → ∃ z ∈ frontier S,
      0 < z 0 ∧ z 0 < δ ∧ z 0 ≤ z 1 ∧ z 1 ≤ 1 ∧ L * z 0 < z 1) :
    ¬ Entropy.IsSemialgebraic S := by
  intro hsemi
  obtain ⟨P, hP, hvanish⟩ := hsemi.exists_polynomial_frontier
  obtain ⟨n, C, _, hbound⟩ := polynomial_root_linear_bound P hP
  obtain ⟨K, δ, hδ, hup⟩ := hupper n
  obtain ⟨z, hz, hx, hsmall, hxy, hy, hlarge⟩ := hlower (C * (1 + K)) δ hδ
  have he : ![z 0, z 1] = z := by ext i; fin_cases i <;> rfl
  have hb := hbound (z 0) (z 1) K hx hxy hy (by rw [he]; exact hvanish z hz)
    (hup z hz hx hsmall hxy hy)
  exact (not_lt_of_ge hb) hlarge

end DiscreteEntropy
