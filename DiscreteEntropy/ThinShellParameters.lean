/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.ThinShellCounts

/-! Real inequalities for the thin-shell parameters (in the variant formalised here:
`T = n`, `w = 10q`, shells `[nq, (n+1)q)`, `q ≥ 64 (n+11)^(7/3)`). Every inequality is
proved analytically for all even `n ≥ 100`; no numerical certificate is used beyond exact
rational comparisons decided by `norm_num`. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
open scoped Classical
namespace DiscreteEntropy.ThinShell

theorem two_pi_e_le : 2 * Real.pi * Real.exp 1 ≤ 17.08 := by
  have h := mul_le_mul Real.pi_lt_d4.le Real.exp_one_lt_d9.le (Real.exp_pos 1).le (by norm_num)
  nlinarith

theorem two_pi_e_pos : 0 < 2 * Real.pi * Real.exp 1 := by
  have := Real.pi_pos; have := Real.exp_pos 1; positivity

/-- `cn (2k) (2k)^k ≤ (2πe)^k`, from `k^k/k! ≤ e^k`. -/
theorem cn_mul_le (k : ℕ) :
    cn (2 * k) * (((2 * k : ℕ) : ℝ)) ^ k ≤ (2 * Real.pi * Real.exp 1) ^ k := by
  rw [cn_even]
  have hf : (k : ℝ) ^ k / k.factorial ≤ Real.exp k := Real.pow_div_factorial_le_exp k (by positivity) k
  have hek : Real.exp (k : ℝ) = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul]; ring_nf
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hid : Real.pi ^ k / (k.factorial : ℝ) * (((2 * k : ℕ) : ℝ)) ^ k =
      (2 * Real.pi) ^ k * ((k : ℝ) ^ k / k.factorial) := by
    push_cast; rw [mul_pow, mul_pow]; field_simp
  rw [hid, mul_pow (2 * Real.pi)]
  exact mul_le_mul_of_nonneg_left (hf.trans hek.le) (by positivity)

/-- `cn (2k+2) = cn (2k) π/(k+1)`. -/
theorem cn_step (k : ℕ) : cn (2 * (k + 1)) = cn (2 * k) * (Real.pi / (k + 1)) := by
  rw [cn_even, cn_even, Nat.factorial_succ]
  push_cast
  have : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  field_simp
  ring

theorem sqrt_scale_add (m : ℝ) (hm : 0 ≤ m) (k : ℕ) :
    (Real.sqrt (m * (2 * k)) + Real.sqrt (2 * k) / 2) ^ (2 * k) =
      ((2 * k : ℝ)) ^ k * (Real.sqrt m + 1 / 2) ^ (2 * k) := by
  rw [Real.sqrt_mul hm]
  have h : Real.sqrt m * Real.sqrt (2 * k) + Real.sqrt (2 * k) / 2 =
      Real.sqrt (2 * k) * (Real.sqrt m + 1 / 2) := by ring
  rw [h, mul_pow, pow_mul, Real.sq_sqrt (by positivity)]

theorem sqrt_scale_sub (m : ℝ) (hm : 0 ≤ m) (k : ℕ) :
    (Real.sqrt (m * (2 * k)) - Real.sqrt (2 * k) / 2) ^ (2 * k) =
      ((2 * k : ℝ)) ^ k * (Real.sqrt m - 1 / 2) ^ (2 * k) := by
  rw [Real.sqrt_mul hm]
  have h : Real.sqrt m * Real.sqrt (2 * k) - Real.sqrt (2 * k) / 2 =
      Real.sqrt (2 * k) * (Real.sqrt m - 1 / 2) := by ring
  rw [h, mul_pow, pow_mul, Real.sq_sqrt (by positivity)]

theorem le_of_pow3 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 3 ≤ b ^ 3) : a ≤ b :=
  (pow_le_pow_iff_left₀ ha hb (by norm_num)).mp h

theorem pos_of_cube_ge {q c : ℝ} (hc : 0 < c) (h : c ≤ q ^ 3) : 0 < q := by
  by_contra h0
  push Not at h0
  nlinarith [sq_nonneg q, mul_nonpos_of_nonpos_of_nonneg h0 (sq_nonneg q)]

/-! ### The colour condition -/

/-- Core of the colour count: `((2πe) b0^2)^(7/10) · 9/4 ≤ (√(5q) - 1/2)^2`. -/
theorem col_core (n q : ℝ) (hn : 100 ≤ n) (hq3 : 262144 * (n + 11) ^ 7 ≤ q ^ 3) :
    (2 * Real.pi * Real.exp 1 * (Real.sqrt ((n + 11) * (q + 1)) + 1 / 2) ^ 2) ^ ((7 : ℝ) / 10) *
      (9 / 4) ≤ (Real.sqrt (5 * q) - 1 / 2) ^ 2 := by
  have hn11 : (111 : ℝ) ≤ n + 11 := by linarith
  have hp7 : (111 : ℝ) ^ 7 ≤ (n + 11) ^ 7 := pow_le_pow_left₀ (by norm_num) hn11 7
  have hq0 : 0 < q := pos_of_cube_ge (by positivity) hq3
  have hq6 : (10 : ℝ) ^ 6 ≤ q := le_of_pow3 (by norm_num) hq0.le (by nlinarith)
  -- the vertex radius
  set s := Real.sqrt ((n + 11) * (q + 1)) with hs
  have hs2 : s ^ 2 = (n + 11) * (q + 1) := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs4 : (10 : ℝ) ^ 4 ≤ s := by
    have : ((10 : ℝ) ^ 4) ^ 2 ≤ s ^ 2 := by rw [hs2]; nlinarith
    exact (pow_le_pow_iff_left₀ (by norm_num) hs0 (by norm_num)).mp this
  set X := 2 * Real.pi * Real.exp 1 * (s + 1 / 2) ^ 2 with hX
  have hb2 : (s + 1 / 2) ^ 2 ≤ 1.0002 * ((n + 11) * (q + 1)) := by
    rw [← hs2]; nlinarith
  have hq1 : (n + 11) * (q + 1) ≤ 1.000001 * ((n + 11) * q) := by nlinarith
  have hX0 : 0 ≤ X := by have := two_pi_e_pos; positivity
  have hXle : X ≤ 17.09 * ((n + 11) * q) := by
    have h1 := two_pi_e_le
    have h2 : (s + 1 / 2) ^ 2 ≤ 1.0002 * (1.000001 * ((n + 11) * q)) := by nlinarith
    have h3 : X ≤ 17.08 * (1.0002 * (1.000001 * ((n + 11) * q))) := by
      rw [hX]
      exact mul_le_mul h1 h2 (by positivity) (by norm_num)
    nlinarith
  -- the colour radius
  set r := Real.sqrt (5 * q) with hr
  have hr2 : r ^ 2 = 5 * q := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrq : r ≤ 0.01 * q := by
    have : r ^ 2 ≤ (0.01 * q) ^ 2 := by rw [hr2]; nlinarith
    exact (pow_le_pow_iff_left₀ hr0 (by positivity) (by norm_num)).mp this
  set Y := (r - 1 / 2) ^ 2 with hY
  have hYge : 4.99 * q ≤ Y := by rw [hY]; nlinarith
  -- the comparison, raised to the tenth power
  set Z := X ^ ((7 : ℝ) / 10) with hZ
  have hZ0 : 0 ≤ Z := Real.rpow_nonneg hX0 _
  have hZ10 : Z ^ 10 = X ^ 7 := by
    rw [hZ, ← Real.rpow_natCast, ← Real.rpow_mul hX0]
    norm_num
  have hnum : (17.09 : ℝ) ^ 7 * (9 / 4) ^ 10 ≤ 4.99 ^ 10 * 262144 := by norm_num
  have hpow : (Z * (9 / 4)) ^ 10 ≤ Y ^ 10 := by
    rw [mul_pow, hZ10]
    have h1 : X ^ 7 ≤ (17.09 * ((n + 11) * q)) ^ 7 := pow_le_pow_left₀ hX0 hXle 7
    have h2 : (4.99 * q) ^ 10 ≤ Y ^ 10 := pow_le_pow_left₀ (by positivity) hYge 10
    have h3 : (17.09 * ((n + 11) * q)) ^ 7 * (9 / 4) ^ 10 ≤ (4.99 * q) ^ 10 := by
      have e1 : (17.09 * ((n + 11) * q)) ^ 7 * (9 / 4) ^ 10 =
          ((17.09 : ℝ) ^ 7 * (9 / 4) ^ 10) * ((n + 11) ^ 7 * q ^ 7) := by ring
      have e2 : (4.99 * q) ^ 10 = (4.99 : ℝ) ^ 10 * (q ^ 3 * q ^ 7) := by ring
      rw [e1, e2]
      have hq7 : 0 ≤ q ^ 7 := by positivity
      have h4 : (4.99 : ℝ) ^ 10 * 262144 * ((n + 11) ^ 7 * q ^ 7) ≤ (4.99 : ℝ) ^ 10 * (q ^ 3 * q ^ 7) := by
        have := mul_le_mul_of_nonneg_right hq3 hq7
        nlinarith
      have h5 := mul_le_mul_of_nonneg_right hnum (show 0 ≤ (n + 11) ^ 7 * q ^ 7 by positivity)
      linarith
    calc X ^ 7 * (9 / 4) ^ 10 ≤ (17.09 * ((n + 11) * q)) ^ 7 * (9 / 4) ^ 10 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ (4.99 * q) ^ 10 := h3
      _ ≤ Y ^ 10 := h2
  exact (pow_le_pow_iff_left₀ (by positivity) (by rw [hY]; positivity) (by norm_num)).mp hpow

/-! ### The density condition -/

/-- `P^n - Q^n ≥ 0.32 e^-6 R^n` for the annulus `[nq, (n+1)q)` against the side ball. -/
theorem dens_core (k : ℕ) (n q : ℝ) (hk : (2 * k : ℝ) = n) (hn : 100 ≤ n) (hq : 10 ^ 4 * n ≤ q) :
    0.32 * Real.exp (-6) * (Real.sqrt ((n + 11) * (q + 1)) + 1 / 2) ^ (2 * k) ≤
      (Real.sqrt ((n + 1) * q) - 1 / 2) ^ (2 * k) - (Real.sqrt (n * q) + 1 / 2) ^ (2 * k) := by
  have hn0 : 0 < n := by linarith
  have hq0 : 0 < q := by nlinarith
  set A0 := Real.sqrt (n * q) with hA0
  set A := Real.sqrt ((n + 1) * q) with hA
  set B := Real.sqrt ((n + 11) * (q + 1)) with hB
  have hA02 : A0 ^ 2 = n * q := Real.sq_sqrt (by positivity)
  have hA2 : A ^ 2 = (n + 1) * q := Real.sq_sqrt (by positivity)
  have hB2 : B ^ 2 = (n + 11) * (q + 1) := Real.sq_sqrt (by positivity)
  have hA00 : 0 ≤ A0 := Real.sqrt_nonneg _
  have hA0' : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hA0big : 100 * n ≤ A0 := by
    have : (100 * n) ^ 2 ≤ A0 ^ 2 := by rw [hA02]; nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) hA00 (by norm_num)).mp this
  -- A ≥ A0 (1 + 0.495/n), written as n A ≥ (n + 0.495) A0
  have hAA0 : (n + 0.495) * A0 ≤ n * A := by
    have : ((n + 0.495) * A0) ^ 2 ≤ (n * A) ^ 2 := by
      rw [mul_pow, mul_pow, hA02, hA2]; nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp this
  set P := A - 1 / 2 with hP
  set Q := A0 + 1 / 2 with hQ
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  have hPQ : (1 + 0.48 / n) * Q ≤ P := by
    have h1 : (1 + 0.48 / n) * Q = Q + 0.48 * Q / n := by ring
    rw [h1, hP, hQ]
    have h2 : 0.48 * (A0 + 1 / 2) / n ≤ A - 1 / 2 - (A0 + 1 / 2) := by
      rw [div_le_iff₀ hn0]; nlinarith
    linarith
  have hP0 : 0 ≤ P := le_trans (by positivity) hPQ
  -- Bernoulli: P^n ≥ 1.48 Q^n
  have hbern : 1.48 * Q ^ (2 * k) ≤ P ^ (2 * k) := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 0.48 / n by
      have : 0 ≤ 0.48 / n := by positivity
      linarith) (2 * k)
    have h2 : (1 : ℝ) + ((2 * k : ℕ) : ℝ) * (0.48 / n) = 1.48 := by
      push_cast; rw [hk]; field_simp; ring
    rw [h2] at h1
    have h3 : ((1 + 0.48 / n) * Q) ^ (2 * k) ≤ P ^ (2 * k) :=
      pow_le_pow_left₀ (by positivity) hPQ _
    rw [mul_pow] at h3
    nlinarith [pow_pos hQ0 (2 * k)]
  -- the side radius: B + 1/2 ≤ (1 + 6/n) P
  have hBA : n * B ≤ (n + 5.5) * A := by
    have : (n * B) ^ 2 ≤ ((n + 5.5) * A) ^ 2 := by
      rw [mul_pow, mul_pow, hB2, hA2]; nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp this
  have hAbig : A0 ≤ A := by
    have : A0 ^ 2 ≤ A ^ 2 := by rw [hA02, hA2]; nlinarith
    exact (pow_le_pow_iff_left₀ hA00 hA0' (by norm_num)).mp this
  have hR : B + 1 / 2 ≤ (1 + 6 / n) * P := by
    have h1 : (1 + 6 / n) * P = P + 6 * P / n := by ring
    rw [h1, hP]
    have h2 : B + 1 / 2 - (A - 1 / 2) ≤ 6 * (A - 1 / 2) / n := by
      rw [le_div_iff₀ hn0]; nlinarith
    linarith
  have hR0 : 0 ≤ B + 1 / 2 := by positivity
  have hexp : (1 + 6 / n) ^ (2 * k) ≤ Real.exp 6 := by
    have h1 : 1 + 6 / n ≤ Real.exp (6 / n) := by
      have := Real.add_one_le_exp (6 / n); linarith
    calc (1 + 6 / n) ^ (2 * k) ≤ Real.exp (6 / n) ^ (2 * k) :=
          pow_le_pow_left₀ (by positivity) h1 _
      _ = Real.exp 6 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; rw [hk]; field_simp
  have hRn : (B + 1 / 2) ^ (2 * k) ≤ Real.exp 6 * P ^ (2 * k) := by
    calc (B + 1 / 2) ^ (2 * k) ≤ ((1 + 6 / n) * P) ^ (2 * k) := pow_le_pow_left₀ hR0 hR _
      _ = (1 + 6 / n) ^ (2 * k) * P ^ (2 * k) := mul_pow _ _ _
      _ ≤ Real.exp 6 * P ^ (2 * k) := mul_le_mul_of_nonneg_right hexp (by positivity)
  have he6 : Real.exp (-6) * Real.exp 6 = 1 := by rw [← Real.exp_add]; norm_num
  have hPn : 0 ≤ P ^ (2 * k) := by positivity
  have he0 : 0 < Real.exp (-6) := Real.exp_pos _
  have h4 : 0.32 * Real.exp (-6) * (B + 1 / 2) ^ (2 * k) ≤ 0.32 * P ^ (2 * k) := by
    have := mul_le_mul_of_nonneg_left hRn (show 0 ≤ 0.32 * Real.exp (-6) by positivity)
    nlinarith
  nlinarith

/-! ### Maximality of the dimension bounds `q` -/

theorem exp_two_n_ge (n : ℝ) (hn : 0 ≤ n) : (2 * n) ^ 7 / 5040 ≤ Real.exp (2 * n) := by
  have := Real.pow_div_factorial_le_exp (2 * n) (by positivity) 7
  simpa [Nat.factorial] using this

theorem max_core (k : ℕ) (n q q' : ℝ) (hk : (2 * k : ℝ) = n) (hn : 100 ≤ n) (hq : 1 ≤ q)
    (hq' : 1 ≤ q') (hq'3 : q' ^ 3 ≤ 65 ^ 3 * (n + 13) ^ 7)
    (h : n ^ k * (Real.sqrt ((n + 11) * q) - 1 / 2) ^ (2 * k) <
      2 * Real.pi * (n + 2) ^ k * (Real.sqrt ((n + 13) * q') + 1 / 2) ^ (2 * k + 2)) :
    q ^ 3 ≤ 10 ^ 12 * n ^ 7 := by
  by_contra hc
  push Not at hc
  have hn0 : 0 < n := by linarith
  have hk0 : (k : ℝ) ≠ 0 := ne_of_gt (by linarith)
  set a := Real.sqrt ((n + 11) * q) with ha
  set b := Real.sqrt ((n + 13) * q') with hb
  have ha2 : a ^ 2 = (n + 11) * q := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = (n + 13) * q' := Real.sq_sqrt (by positivity)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha10 : 10 ≤ a := by
    have : (10 : ℝ) ^ 2 ≤ a ^ 2 := by rw [ha2]; nlinarith
    exact (pow_le_pow_iff_left₀ (by norm_num) ha0 (by norm_num)).mp this
  have hb10 : 10 ≤ b := by
    have : (10 : ℝ) ^ 2 ≤ b ^ 2 := by rw [hb2]; nlinarith
    exact (pow_le_pow_iff_left₀ (by norm_num) hb0 (by norm_num)).mp this
  set A := a - 1 / 2
  set B := b + 1 / 2
  have hA0 : 0 ≤ A := by simp only [A]; linarith
  have hB0 : 0 < B := by simp only [B]; linarith
  have hA2 : 0.9025 * ((n + 11) * q) ≤ A ^ 2 := by rw [← ha2]; simp only [A]; nlinarith
  have hB2 : B ^ 2 ≤ 1.1025 * ((n + 13) * q') := by rw [← hb2]; simp only [B]; nlinarith
  -- q' ≤ 65 (n+13)^3
  have hq'le : q' ≤ 65 * (n + 13) ^ 3 := by
    apply le_of_pow3 (by linarith) (by positivity)
    have : (n + 13) ^ 7 ≤ (n + 13) ^ 9 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc q' ^ 3 ≤ 65 ^ 3 * (n + 13) ^ 7 := hq'3
      _ ≤ 65 ^ 3 * (n + 13) ^ 9 := by nlinarith
      _ = (65 * (n + 13) ^ 3) ^ 3 := by ring
  -- A^2 ≥ e^4 B^2
  have he1 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
  have he12 : Real.exp 12 ≤ 162800 := by
    have : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc Real.exp 1 ^ 12 ≤ (2.7182818286 : ℝ) ^ 12 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 12
      _ ≤ 162800 := by norm_num
  have hn13 : n + 13 ≤ 1.13 * n := by linarith
  have hn13p : (n + 13) ^ 10 ≤ (1.13 * n) ^ 10 := pow_le_pow_left₀ (by linarith) hn13 10
  have hAB : Real.exp 4 * B ^ 2 ≤ A ^ 2 := by
    apply le_of_pow3 (by positivity) (by positivity)
    have e4 : (Real.exp 4 * B ^ 2) ^ 3 = Real.exp 12 * (B ^ 2) ^ 3 := by
      rw [mul_pow, ← Real.exp_nat_mul]; norm_num
    rw [e4]
    have h1 : (B ^ 2) ^ 3 ≤ (1.1025 * ((n + 13) * q')) ^ 3 := pow_le_pow_left₀ (by positivity) hB2 3
    have h2 : (0.9025 * ((n + 11) * q)) ^ 3 ≤ (A ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) hA2 3
    have h3 : (1.1025 * ((n + 13) * q')) ^ 3 ≤ 1.1025 ^ 3 * (65 ^ 3 * (n + 13) ^ 10) := by
      have : (1.1025 * ((n + 13) * q')) ^ 3 = 1.1025 ^ 3 * ((n + 13) ^ 3 * q' ^ 3) := by ring
      rw [this]
      have h4 : (n + 13) ^ 3 * q' ^ 3 ≤ (n + 13) ^ 3 * (65 ^ 3 * (n + 13) ^ 7) :=
        mul_le_mul_of_nonneg_left hq'3 (by positivity)
      nlinarith
    have h5 : (0.9025 * ((n + 11) * q)) ^ 3 ≥ 0.9025 ^ 3 * (n ^ 3 * (10 ^ 12 * n ^ 7)) := by
      have : (0.9025 * ((n + 11) * q)) ^ 3 = 0.9025 ^ 3 * ((n + 11) ^ 3 * q ^ 3) := by ring
      rw [this]
      have h6 : n ^ 3 ≤ (n + 11) ^ 3 := pow_le_pow_left₀ hn0.le (by linarith) 3
      have h7 : n ^ 3 * (10 ^ 12 * n ^ 7) ≤ (n + 11) ^ 3 * q ^ 3 :=
        mul_le_mul h6 hc.le (by positivity) (by positivity)
      nlinarith
    have h8 : Real.exp 12 * (1.1025 ^ 3 * (65 ^ 3 * (n + 13) ^ 10)) ≤
        162800 * (1.1025 ^ 3 * (65 ^ 3 * (1.13 * n) ^ 10)) := by
      apply mul_le_mul he12 _ (by positivity) (by norm_num)
      nlinarith
    have h9 : 162800 * (1.1025 ^ 3 * (65 ^ 3 * (1.13 * n) ^ 10)) ≤
        0.9025 ^ 3 * (n ^ 3 * (10 ^ 12 * n ^ 7)) := by
      have : (1.13 * n) ^ 10 = 1.13 ^ 10 * n ^ 10 := by ring
      rw [this]
      have hn10 : 0 ≤ n ^ 10 := by positivity
      have hnum : (162800 : ℝ) * (1.1025 ^ 3 * (65 ^ 3 * 1.13 ^ 10)) ≤ 0.9025 ^ 3 * 10 ^ 12 := by
        norm_num
      have e : n ^ 3 * (10 ^ 12 * n ^ 7) = 10 ^ 12 * n ^ 10 := by ring
      rw [e]
      nlinarith
    calc Real.exp 12 * (B ^ 2) ^ 3 ≤ Real.exp 12 * (1.1025 * ((n + 13) * q')) ^ 3 :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ Real.exp 12 * (1.1025 ^ 3 * (65 ^ 3 * (n + 13) ^ 10)) :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ ≤ _ := h8
      _ ≤ _ := h9
      _ ≤ _ := h5
      _ ≤ (A ^ 2) ^ 3 := h2
  -- powers
  have hApow : A ^ (2 * k) = (A ^ 2) ^ k := by rw [pow_mul]
  have hBpow : B ^ (2 * k + 2) = (B ^ 2) ^ k * B ^ 2 := by rw [pow_add, pow_mul]
  have hnk : (n + 2) ^ k ≤ Real.exp 1 * n ^ k := by
    have h1 : (n + 2) ^ k = n ^ k * (1 + 2 / n) ^ k := by
      rw [← mul_pow]; congr 1; field_simp
    have h2 : (1 + 2 / n) ^ k ≤ Real.exp 1 := by
      have h3 : 1 + 2 / n ≤ Real.exp (2 / n) := by
        have := Real.add_one_le_exp (2 / n); linarith
      calc (1 + 2 / n) ^ k ≤ Real.exp (2 / n) ^ k := pow_le_pow_left₀ (by positivity) h3 k
        _ = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; congr 1; rw [← hk]; field_simp
    rw [h1]
    nlinarith [pow_pos hn0 k]
  have hek : Real.exp 4 ^ k = Real.exp (2 * n) := by
    rw [← Real.exp_nat_mul, ← hk]; ring_nf
  have hAk : Real.exp (2 * n) * (B ^ 2) ^ k ≤ (A ^ 2) ^ k := by
    rw [← hek, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hAB k
  rw [hApow, hBpow] at h
  have hnk0 : 0 < n ^ k := pow_pos hn0 k
  have hBk0 : 0 < (B ^ 2) ^ k := by positivity
  have hmain : n ^ k * (B ^ 2) ^ k * Real.exp (2 * n) <
      n ^ k * (B ^ 2) ^ k * (2 * Real.pi * Real.exp 1 * B ^ 2) := by
    have h1 : n ^ k * (Real.exp (2 * n) * (B ^ 2) ^ k) ≤ n ^ k * (A ^ 2) ^ k :=
      mul_le_mul_of_nonneg_left hAk hnk0.le
    have h2 : 2 * Real.pi * (n + 2) ^ k * ((B ^ 2) ^ k * B ^ 2) ≤
        2 * Real.pi * (Real.exp 1 * n ^ k) * ((B ^ 2) ^ k * B ^ 2) := by
      have := Real.pi_pos
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hnk (by positivity)
    nlinarith
  have hfin : Real.exp (2 * n) < 2 * Real.pi * Real.exp 1 * B ^ 2 :=
    lt_of_mul_lt_mul_left hmain (by positivity)
  -- the contradiction e^(2n) ≥ (2n)^7/7! > 2πe B^2
  have hB2' : 2 * Real.pi * Real.exp 1 * B ^ 2 ≤ 17.08 * (1.1025 * ((n + 13) * (65 * (n + 13) ^ 3))) := by
    have h1 : B ^ 2 ≤ 1.1025 * ((n + 13) * (65 * (n + 13) ^ 3)) := by
      refine hB2.trans ?_
      have := mul_le_mul_of_nonneg_left hq'le (show 0 ≤ n + 13 by linarith)
      nlinarith
    exact mul_le_mul two_pi_e_le h1 (by positivity) (by norm_num)
  have hn4 : (n + 13) ^ 4 ≤ (1.13 * n) ^ 4 := pow_le_pow_left₀ (by linarith) hn13 4
  have hE := exp_two_n_ge n hn0.le
  have hn3 : (10 : ℝ) ^ 6 ≤ n ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hn 3; nlinarith
  have hfinal : 17.08 * (1.1025 * ((n + 13) * (65 * (n + 13) ^ 3))) ≤ (2 * n) ^ 7 / 5040 := by
    have e1 : 17.08 * (1.1025 * ((n + 13) * (65 * (n + 13) ^ 3))) =
        17.08 * 1.1025 * 65 * (n + 13) ^ 4 := by ring
    have e2 : (2 * n) ^ 7 / 5040 = 128 / 5040 * (n ^ 3 * n ^ 4) := by ring
    rw [e1, e2]
    have e3 : (1.13 * n) ^ 4 = 1.13 ^ 4 * n ^ 4 := by ring
    rw [e3] at hn4
    have hn40 : 0 ≤ n ^ 4 := by positivity
    have := mul_le_mul_of_nonneg_right hn3 hn40
    nlinarith
  linarith

/-! ### The base scale -/

theorem base_numeric (q : ℝ) (hq : q ≤ 3.8e6) :
    (2 * Real.pi * Real.exp 1) ^ 50 * (Real.sqrt (111 * q) + 1 / 2) ^ 100 ≤ Real.exp 1158 := by
  have hs : Real.sqrt (111 * q) ≤ 20538 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  have hs0 : 0 ≤ Real.sqrt (111 * q) := Real.sqrt_nonneg _
  have hb : (Real.sqrt (111 * q) + 1 / 2) ^ 2 ≤ 20538.5 ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have he : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he23 : (2.718 : ℝ) ^ 23 ≤ Real.exp 23 := by
    have : Real.exp 23 = Real.exp 1 ^ 23 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; exact pow_le_pow_left₀ (by norm_num) he 23
  have hX : 2 * Real.pi * Real.exp 1 * (Real.sqrt (111 * q) + 1 / 2) ^ 2 ≤ Real.exp 23 := by
    have h1 : 2 * Real.pi * Real.exp 1 * (Real.sqrt (111 * q) + 1 / 2) ^ 2 ≤ 17.08 * 20538.5 ^ 2 :=
      mul_le_mul two_pi_e_le hb (by positivity) (by norm_num)
    have h2 : (17.08 : ℝ) * 20538.5 ^ 2 ≤ 2.718 ^ 23 := by norm_num
    linarith
  have h50 : (2 * Real.pi * Real.exp 1) ^ 50 * (Real.sqrt (111 * q) + 1 / 2) ^ 100 =
      (2 * Real.pi * Real.exp 1 * (Real.sqrt (111 * q) + 1 / 2) ^ 2) ^ 50 := by ring
  rw [h50]
  have hX0 : 0 ≤ 2 * Real.pi * Real.exp 1 * (Real.sqrt (111 * q) + 1 / 2) ^ 2 := by
    have := two_pi_e_pos; positivity
  calc (2 * Real.pi * Real.exp 1 * (Real.sqrt (111 * q) + 1 / 2) ^ 2) ^ 50 ≤ Real.exp 23 ^ 50 :=
        pow_le_pow_left₀ hX0 hX 50
    _ = Real.exp 1150 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ Real.exp 1158 := Real.exp_le_exp.mpr (by norm_num)

/-! ### `q_min` -/

/-- The least admissible `q` at dimension `n`. -/
def qmin (n : ℕ) : ℕ := ⌈64 * ((n : ℝ) + 11) ^ ((7 : ℝ) / 3)⌉₊

theorem rpow73_cube (x : ℝ) (hx : 0 ≤ x) : (x ^ ((7 : ℝ) / 3)) ^ 3 = x ^ 7 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

theorem qmin_ge (n : ℕ) : 262144 * ((n : ℝ) + 11) ^ 7 ≤ ((qmin n : ℕ) : ℝ) ^ 3 := by
  have h := Nat.le_ceil (64 * ((n : ℝ) + 11) ^ ((7 : ℝ) / 3))
  have h0 : 0 ≤ 64 * ((n : ℝ) + 11) ^ ((7 : ℝ) / 3) := by positivity
  have h3 := pow_le_pow_left₀ h0 h 3
  rw [mul_pow, rpow73_cube _ (by positivity)] at h3
  unfold qmin
  linarith

theorem qmin_le (n : ℕ) : ((qmin n : ℕ) : ℝ) ^ 3 ≤ 65 ^ 3 * ((n : ℝ) + 11) ^ 7 := by
  have h0 : 0 ≤ 64 * ((n : ℝ) + 11) ^ ((7 : ℝ) / 3) := by positivity
  have h := Nat.ceil_lt_add_one h0
  have h1 : (1 : ℝ) ≤ ((n : ℝ) + 11) ^ ((7 : ℝ) / 3) :=
    Real.one_le_rpow (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by norm_num)
  have h2 : ((qmin n : ℕ) : ℝ) ≤ 65 * ((n : ℝ) + 11) ^ ((7 : ℝ) / 3) := by unfold qmin; linarith
  have h3 := pow_le_pow_left₀ (by positivity) h2 3
  rw [mul_pow, rpow73_cube _ (by positivity)] at h3
  exact h3

theorem qmin_100 : ((qmin 100 : ℕ) : ℝ) ≤ 3.8e6 := by
  have h0 : 0 ≤ 64 * ((100 : ℕ) + 11 : ℝ) ^ ((7 : ℝ) / 3) := by positivity
  have h := Nat.ceil_lt_add_one h0
  have hx : ((100 : ℕ) + 11 : ℝ) ^ ((7 : ℝ) / 3) ≤ 59360 := by
    apply le_of_pow3 (by positivity) (by norm_num)
    rw [rpow73_cube _ (by positivity)]
    norm_num
  unfold qmin
  push_cast at h hx ⊢
  linarith

end DiscreteEntropy.ThinShell
