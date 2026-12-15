/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.ThinShellScale
import DiscreteEntropy.ThinShellAssembly

/-! Consequences of the scale choice in real form (dimension `n = 2k`, `nR = 2k` as a real):
`262144 (n+11)^7 ≤ q^3`, `N ≤ cn n · n^k · R^n`, `log N ≥ n`, `q^3 ≤ 10^12 n^7`
(maximality of `n`), and `α q ≤ 10^4 e^-24`. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped Classical
namespace DiscreteEntropy.ThinShell

theorem real_q3 (k q : ℕ) (hqge : qmin (2 * k) ≤ q) (nR : ℝ) (hnR : (2 * k : ℝ) = nR) :
    262144 * (nR + 11) ^ 7 ≤ (q : ℝ) ^ 3 := by
  have h1 := qmin_ge (2 * k)
  have hcast : ((2 * k : ℕ) : ℝ) = nR := by push_cast; exact hnR
  rw [hcast] at h1
  have h2 : ((qmin (2 * k) : ℕ) : ℝ) ≤ q := by exact_mod_cast hqge
  have h3 := pow_le_pow_left₀ (by positivity) h2 3
  linarith

theorem N_upper (k q N : ℕ) (hk0 : 0 < k) (hqnext : N < Phi (2 * k) (q + 1)) (nR : ℝ)
    (hnR : (2 * k : ℝ) = nR) :
    (N : ℝ) ≤ cn (2 * k) * nR ^ k * (Real.sqrt ((nR + 11) * ((q : ℝ) + 1)) + 1 / 2) ^ (2 * k) := by
  have h1 := count_upper' k ((2 * k + 11) * (q + 1)) hk0 nR ((nR + 11) * ((q : ℝ) + 1)) hnR
    (by push_cast; rw [← hnR])
  have h2 : (N : ℝ) ≤ ((Phi (2 * k) (q + 1) : ℕ) : ℝ) := by exact_mod_cast hqnext.le
  unfold Phi at h2
  exact h2.trans h1

theorem logN_ge (k q N : ℕ) (hk0 : 0 < k) (hq1 : 1 ≤ q) (hQq : Phi (2 * k) q ≤ N) (nR : ℝ)
    (hnR : (2 * k : ℝ) = nR) : nR ≤ Real.log N := by
  have h3 := Phi_ge3 (2 * k) q (by omega) hq1
  have h4 : ((3 : ℝ)) ^ (2 * k) ≤ N := by exact_mod_cast h3.trans hQq
  have h5 := Real.log_le_log (by positivity) h4
  rw [Real.log_pow] at h5
  have hl3 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  push_cast at h5
  rw [hnR] at h5
  have hn0 : 0 ≤ nR := by rw [← hnR]; positivity
  nlinarith

theorem q_max (k q N : ℕ) (hk50 : 50 ≤ k) (hq1 : 1 ≤ q) (hQq : Phi (2 * k) q ≤ N)
    (hnext : N < Phi (2 * (k + 1)) (qmin (2 * (k + 1)))) (nR : ℝ) (hnR : (2 * k : ℝ) = nR) :
    (q : ℝ) ^ 3 ≤ 10 ^ 12 * nR ^ 7 := by
  have hk0 : 0 < k := by omega
  have hnR100 : (100 : ℝ) ≤ nR := by
    have : (50 : ℝ) ≤ k := by exact_mod_cast hk50
    linarith
  have hqR1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hcn0 := cn_pos (2 * k)
  have hq'1 := qmin_pos (2 * (k + 1))
  have hq'3 := qmin_le (2 * (k + 1))
  have hn2 : (2 * ((k + 1 : ℕ) : ℝ)) = nR + 2 := by push_cast; rw [← hnR]; ring
  have hmaxh : nR ^ k * (Real.sqrt ((nR + 11) * q) - 1 / 2) ^ (2 * k) <
      2 * Real.pi * (nR + 2) ^ k *
        (Real.sqrt ((nR + 13) * ((qmin (2 * (k + 1)) : ℕ) : ℝ)) + 1 / 2) ^ (2 * k + 2) := by
    have h1 := count_lower' k ((2 * k + 11) * q) hk0 (by nlinarith) nR ((nR + 11) * q) hnR
      (by push_cast; rw [← hnR])
    have h2 : ((Phi (2 * k) q : ℕ) : ℝ) ≤ N := by exact_mod_cast hQq
    have h4 : (N : ℝ) < ((Phi (2 * (k + 1)) (qmin (2 * (k + 1))) : ℕ) : ℝ) := by exact_mod_cast hnext
    have h3 := count_upper' (k + 1) ((2 * (k + 1) + 11) * qmin (2 * (k + 1))) (by omega) (nR + 2)
      ((nR + 13) * ((qmin (2 * (k + 1)) : ℕ) : ℝ)) hn2 (by push_cast; rw [← hnR]; ring)
    unfold Phi at h2 h4
    rw [cn_step k] at h3
    have e1 : cn (2 * k) * (Real.pi / ((k : ℝ) + 1)) * (nR + 2) ^ (k + 1) *
        (Real.sqrt ((nR + 13) * ((qmin (2 * (k + 1)) : ℕ) : ℝ)) + 1 / 2) ^ (2 * (k + 1)) =
        cn (2 * k) * (2 * Real.pi * (nR + 2) ^ k *
          (Real.sqrt ((nR + 13) * ((qmin (2 * (k + 1)) : ℕ) : ℝ)) + 1 / 2) ^ (2 * k + 2)) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_succ]
      have : (k : ℝ) + 1 ≠ 0 := by positivity
      rw [← hnR]
      field_simp
    have h5 : cn (2 * k) * (nR ^ k * (Real.sqrt ((nR + 11) * q) - 1 / 2) ^ (2 * k)) <
        cn (2 * k) * (2 * Real.pi * (nR + 2) ^ k *
          (Real.sqrt ((nR + 13) * ((qmin (2 * (k + 1)) : ℕ) : ℝ)) + 1 / 2) ^ (2 * k + 2)) := by
      rw [← e1, ← mul_assoc]; linarith
    exact lt_of_mul_lt_mul_left h5 hcn0.le
  have hq'1R : (1 : ℝ) ≤ ((qmin (2 * (k + 1)) : ℕ) : ℝ) := by exact_mod_cast hq'1
  have hq'3' : ((qmin (2 * (k + 1)) : ℕ) : ℝ) ^ 3 ≤ 65 ^ 3 * (nR + 13) ^ 7 := by
    have e : ((2 * (k + 1) : ℕ) : ℝ) + 11 = nR + 13 := by push_cast; rw [← hnR]; ring
    rw [e] at hq'3; exact hq'3
  exact max_core k nR q _ hnR hnR100 hqR1 hq'1R hq'3' hmaxh

theorem alpha_q (N q : ℕ) (nR : ℝ) (hnR100 : 100 ≤ nR) (hlogN : nR ≤ Real.log N)
    (hqmax : (q : ℝ) ^ 3 ≤ 10 ^ 12 * nR ^ 7) : thinAlpha N * q ≤ 10 ^ 4 * Real.exp (-24) := by
  have hlogN0 : 0 < Real.log N := by linarith
  have hq73 : (q : ℝ) ≤ 10 ^ 4 * nR ^ ((7 : ℝ) / 3) := by
    apply le_of_pow3 (by positivity) (by positivity)
    rw [mul_pow, rpow73_cube _ (by positivity)]
    linarith
  have hr : nR ^ ((7 : ℝ) / 3) ≤ (Real.log N) ^ ((7 : ℝ) / 3) :=
    Real.rpow_le_rpow (by positivity) hlogN (by norm_num)
  have hL0 : 0 < (Real.log N) ^ ((7 : ℝ) / 3) := Real.rpow_pos_of_pos hlogN0 _
  unfold thinAlpha
  rw [div_mul_eq_mul_div, div_le_iff₀ hL0]
  have := mul_le_mul_of_nonneg_left (hq73.trans (mul_le_mul_of_nonneg_left hr (by norm_num)))
    (Real.exp_pos (-24)).le
  linarith

end DiscreteEntropy.ThinShell
