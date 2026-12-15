/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.ThinShellBounds

/-! The two count inequalities required by `witness_of_counts` at the chosen scale:
density (`α N q 5n ≤ (n-4)(S_{(n+1)q} - S_{nq})`) and colours (`N^(7/10) B(n) ≤ B(5qn)`). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped Classical
namespace DiscreteEntropy.ThinShell

theorem exp18_ge : (262144 : ℝ) ≤ Real.exp 18 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have : Real.exp 18 = Real.exp 1 ^ 18 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  calc (262144 : ℝ) = 2 ^ 18 := by norm_num
    _ ≤ Real.exp 1 ^ 18 := pow_le_pow_left₀ (by norm_num) h1 18

theorem dens_const (nR : ℝ) (hnR100 : 100 ≤ nR) :
    10 ^ 4 * Real.exp (-24) * (5 * nR) ≤ (nR - 4) * (0.32 * Real.exp (-6)) := by
  have e : Real.exp (-6) = Real.exp 18 * Real.exp (-24) := by rw [← Real.exp_add]; norm_num
  rw [e]
  have h0 := Real.exp_pos (-24)
  have h1 : 5 * 10 ^ 4 * nR ≤ 0.32 * Real.exp 18 * (nR - 4) := by nlinarith [exp18_ge]
  nlinarith [mul_le_mul_of_nonneg_left h1 h0.le]

theorem q_ge_n (nR q : ℝ) (hnR100 : 100 ≤ nR) (hq3 : 262144 * (nR + 11) ^ 7 ≤ q ^ 3) :
    10 ^ 4 * nR ≤ q := by
  have hq0 : 0 < q := pos_of_cube_ge (by positivity) hq3
  apply le_of_pow3 (by positivity) hq0.le
  have h1 : nR ^ 3 * 111 ^ 4 ≤ (nR + 11) ^ 7 := by
    have e : (nR + 11) ^ 7 = (nR + 11) ^ 3 * (nR + 11) ^ 4 := by ring
    rw [e]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 3)
      (pow_le_pow_left₀ (by norm_num) (by linarith) 4) (by norm_num) (by positivity)
  have h2 : (10 ^ 4 * nR) ^ 3 = 10 ^ 12 * nR ^ 3 := by ring
  rw [h2]
  nlinarith [pow_pos (show (0 : ℝ) < nR by linarith) 3]

theorem dens_ineq (k q N : ℕ) (hk0 : 0 < k) (hq1 : 1 ≤ q) (nR : ℝ) (hnR : (2 * k : ℝ) = nR)
    (hnR100 : 100 ≤ nR) (hq3 : 262144 * (nR + 11) ^ 7 ≤ (q : ℝ) ^ 3)
    (hNup : (N : ℝ) ≤ cn (2 * k) * nR ^ k * (Real.sqrt ((nR + 11) * ((q : ℝ) + 1)) + 1 / 2) ^ (2 * k))
    (hαq : thinAlpha N * q ≤ 10 ^ 4 * Real.exp (-24)) :
    thinAlpha N * N * (q * (5 * ((2 * k : ℕ) : ℝ))) ≤
      (((2 * k : ℕ) : ℝ) - 4) * (((ball (2 * k) ((2 * k * q + q) * (2 * k))).card : ℝ) -
        (ball (2 * k) (2 * k * q * (2 * k))).card) := by
  have hcast : ((2 * k : ℕ) : ℝ) = nR := by push_cast; exact hnR
  rw [hcast]
  have hqn := q_ge_n nR q hnR100 hq3
  have hd := dens_core k nR q hnR hnR100 hqn
  have hP := count_lower' k ((2 * k) * q + q) hk0 (by nlinarith) nR ((nR + 1) * q) hnR
    (by push_cast; rw [← hnR]; ring)
  have hQ := count_upper' k ((2 * k) * q) hk0 nR (nR * q) hnR (by push_cast; rw [← hnR])
  obtain ⟨C, hC⟩ : ∃ C : ℝ, cn (2 * k) * nR ^ k = C := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [← hC]; have := cn_pos (2 * k); positivity
  rw [hC] at hP hQ hNup
  have hn4 : (0 : ℝ) ≤ nR - 4 := by linarith
  have hconst := dens_const nR hnR100
  obtain ⟨R, hR⟩ : ∃ R : ℝ, Real.sqrt ((nR + 11) * ((q : ℝ) + 1)) + 1 / 2 = R := ⟨_, rfl⟩
  rw [hR] at hNup hd
  have hR0 : 0 ≤ R ^ (2 * k) := by rw [← hR]; positivity
  have hL : thinAlpha N * N * (q * (5 * nR)) ≤ 10 ^ 4 * Real.exp (-24) * (5 * nR) * (C * R ^ (2 * k)) := by
    have h1 : thinAlpha N * N * (q * (5 * nR)) = (thinAlpha N * q) * (5 * nR) * N := by ring
    rw [h1]
    have h2 : (thinAlpha N * q) * (5 * nR) ≤ 10 ^ 4 * Real.exp (-24) * (5 * nR) :=
      mul_le_mul_of_nonneg_right hαq (by positivity)
    calc (thinAlpha N * q) * (5 * nR) * N ≤ 10 ^ 4 * Real.exp (-24) * (5 * nR) * N :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hNup (by positivity)
  have h6 : (10 ^ 4 * Real.exp (-24) * (5 * nR)) * (C * R ^ (2 * k)) ≤
      ((nR - 4) * (0.32 * Real.exp (-6))) * (C * R ^ (2 * k)) :=
    mul_le_mul_of_nonneg_right hconst (by positivity)
  have h7 : ((nR - 4) * (0.32 * Real.exp (-6))) * (C * R ^ (2 * k)) =
      (nR - 4) * C * (0.32 * Real.exp (-6) * R ^ (2 * k)) := by ring
  have h8 := mul_le_mul_of_nonneg_left hd (mul_nonneg hn4 hC0.le)
  have h9 : (nR - 4) * C * ((Real.sqrt ((nR + 1) * q) - 1 / 2) ^ (2 * k) -
      (Real.sqrt (nR * q) + 1 / 2) ^ (2 * k)) ≤
      (nR - 4) * (((ball (2 * k) ((2 * k * q + q) * (2 * k))).card : ℝ) -
        (ball (2 * k) (2 * k * q * (2 * k))).card) := by
    have : C * ((Real.sqrt ((nR + 1) * q) - 1 / 2) ^ (2 * k) -
        (Real.sqrt (nR * q) + 1 / 2) ^ (2 * k)) ≤
        ((ball (2 * k) ((2 * k * q + q) * (2 * k))).card : ℝ) -
          (ball (2 * k) (2 * k * q * (2 * k))).card := by
      rw [mul_sub]; linarith
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this hn4
  exact hL.trans (h6.trans (h7.le.trans (h8.trans h9)))

theorem col_ineq (k q N : ℕ) (hk0 : 0 < k) (hq1 : 1 ≤ q) (nR : ℝ) (hnR : (2 * k : ℝ) = nR)
    (hnR100 : 100 ≤ nR) (hq3 : 262144 * (nR + 11) ^ 7 ≤ (q : ℝ) ^ 3)
    (hNup : (N : ℝ) ≤ cn (2 * k) * nR ^ k * (Real.sqrt ((nR + 11) * ((q : ℝ) + 1)) + 1 / 2) ^ (2 * k)) :
    (N : ℝ) ^ ((1 : ℝ) / 2 + 1 / 5) * (ball (2 * k) (2 * k)).card ≤ (ball (2 * k) (5 * q * (2 * k))).card := by
  have hcast : ((2 * k : ℕ) : ℝ) = nR := by push_cast; exact hnR
  have hcnk := cn_mul_le k
  rw [hcast] at hcnk
  have hcc := col_core nR q hnR100 hq3
  obtain ⟨X, hX⟩ : ∃ X : ℝ,
      2 * Real.pi * Real.exp 1 * (Real.sqrt ((nR + 11) * ((q : ℝ) + 1)) + 1 / 2) ^ 2 = X := ⟨_, rfl⟩
  rw [hX] at hcc
  have hX0 : 0 ≤ X := by rw [← hX]; have := two_pi_e_pos; positivity
  have hNX : (N : ℝ) ≤ X ^ k := by
    refine hNup.trans ?_
    have e : X ^ k = (2 * Real.pi * Real.exp 1) ^ k *
        (Real.sqrt ((nR + 11) * ((q : ℝ) + 1)) + 1 / 2) ^ (2 * k) := by
      rw [← hX, mul_pow, pow_mul]
    rw [e]
    exact mul_le_mul_of_nonneg_right hcnk (by positivity)
  have hexp : (N : ℝ) ^ ((1 : ℝ) / 2 + 1 / 5) ≤ (X ^ ((7 : ℝ) / 10)) ^ k := by
    have h1 : (N : ℝ) ^ ((1 : ℝ) / 2 + 1 / 5) ≤ (X ^ k) ^ ((7 : ℝ) / 10) := by
      rw [show (1 : ℝ) / 2 + 1 / 5 = 7 / 10 by norm_num]
      exact Real.rpow_le_rpow (by positivity) hNX (by norm_num)
    have h2 : (X ^ k) ^ ((7 : ℝ) / 10) = (X ^ ((7 : ℝ) / 10)) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hX0, ← Real.rpow_mul hX0,
        mul_comm]
    rw [h2] at h1; exact h1
  have hB1 := count_upper' k 1 hk0 nR 1 hnR (by norm_num)
  have hB5 := count_lower' k (5 * q) hk0 (by omega) nR (5 * q) hnR (by push_cast; ring)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, cn (2 * k) * nR ^ k = C := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [← hC]; have := cn_pos (2 * k); positivity
  rw [hC] at hB1 hB5
  have hY0 : 0 ≤ X ^ ((7 : ℝ) / 10) := Real.rpow_nonneg hX0 _
  have hB1' : ((ball (2 * k) (2 * k)).card : ℝ) ≤ C * (9 / 4) ^ k := by
    rw [one_mul, Real.sqrt_one, pow_mul] at hB1
    norm_num at hB1; exact hB1
  have hB5' : C * ((Real.sqrt (5 * q) - 1 / 2) ^ 2) ^ k ≤ ((ball (2 * k) (5 * q * (2 * k))).card : ℝ) := by
    rw [← pow_mul]; exact hB5
  have hbase : (X ^ ((7 : ℝ) / 10)) ^ k * (9 / 4) ^ k ≤ ((Real.sqrt (5 * q) - 1 / 2) ^ 2) ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hcc k
  calc (N : ℝ) ^ ((1 : ℝ) / 2 + 1 / 5) * ((ball (2 * k) (2 * k)).card : ℝ)
      ≤ (X ^ ((7 : ℝ) / 10)) ^ k * (C * (9 / 4) ^ k) :=
        mul_le_mul hexp hB1' (by positivity) (by positivity)
    _ = C * ((X ^ ((7 : ℝ) / 10)) ^ k * (9 / 4) ^ k) := by ring
    _ ≤ C * ((Real.sqrt (5 * q) - 1 / 2) ^ 2) ^ k := mul_le_mul_of_nonneg_left hbase hC0.le
    _ ≤ _ := hB5'

end DiscreteEntropy.ThinShell
