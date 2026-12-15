/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.ThinShellFamily
import DiscreteEntropy.ThinShellParameters

/-! Lattice-count helpers and the scale choice: for every `N ≥ e^1158` an even
dimension `n = 2k ≥ 100` (largest with `Φ_n(q_min n) ≤ N`) and `q` (largest with `Φ_n(q) ≤ N`). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped Classical
namespace DiscreteEntropy.ThinShell
open DiscreteEntropy.InducedMatching

/-- The side count at parameters `(n, q)`. -/
def Phi (n q : ℕ) : ℕ := (ball n ((n + 11) * q * n)).card

theorem line_card (n S m : ℕ) (hn : 0 < n) (hm : m ^ 2 < S) : m + 1 ≤ (ball n S).card := by
  set o : Fin n := ⟨0, hn⟩
  let f : Fin (m + 1) → Pt n := fun i l => if l = o then (i : ℤ) else 0
  have hf : Function.Injective f := by
    intro i i' h
    have := congrFun h o
    simp only [f, if_pos rfl] at this
    exact Fin.ext (by exact_mod_cast this)
  have hnsq : ∀ i : Fin (m + 1), nsq (f i) = (i : ℤ) ^ 2 := by
    intro i
    unfold nsq
    simp only [f]
    rw [Finset.sum_eq_single o]
    · simp
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (Finset.mem_univ o) h
  have hsub : Finset.univ.image f ⊆ ball n S := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [mem_ball, hnsq]
    have hi : (i : ℕ) ≤ m := Nat.lt_succ_iff.mp i.isLt
    have : (i : ℕ) ^ 2 < S := lt_of_le_of_lt (Nat.pow_le_pow_left hi 2) hm
    exact_mod_cast this
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin] at this
  exact this

theorem cube3_card (n S : ℕ) (hS : n < S) : 3 ^ n ≤ (ball n S).card := by
  set box := Fintype.piFinset fun _ : Fin n => Finset.Icc (-1 : ℤ) 1
  have hcard : box.card = 3 ^ n := by
    rw [Fintype.card_piFinset, Int.card_Icc]; simp
  have hsub : box ⊆ ball n S := by
    intro x hx
    rw [mem_ball]
    have hx' := Fintype.mem_piFinset.mp hx
    have hb : ∀ i, x i ^ 2 ≤ 1 := by
      intro i
      have := Finset.mem_Icc.mp (hx' i)
      nlinarith
    have : nsq x ≤ n := by
      unfold nsq
      calc ∑ i, x i ^ 2 ≤ ∑ _i : Fin n, (1 : ℤ) := Finset.sum_le_sum (fun i _ => hb i)
        _ = n := by simp
    have hS' : (n : ℤ) < S := by exact_mod_cast hS
    linarith
  rw [← hcard]; exact Finset.card_le_card hsub

theorem Phi_ge3 (n q : ℕ) (hn : 0 < n) (hq : 1 ≤ q) : 3 ^ n ≤ Phi n q := by
  apply cube3_card
  have h2 : 2 ≤ (n + 11) * q := by nlinarith
  calc n < 2 * n := by omega
    _ ≤ (n + 11) * q * n := Nat.mul_le_mul_right n h2

theorem le_Phi_sq (n q : ℕ) (hn : 0 < n) : q ≤ Phi n q ^ 2 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · have h1 := Nat.sqrt_le' q
    have h2 := Nat.lt_succ_sqrt' q
    have h3 : q < (n + 11) * q * n := by
      have : 1 * q * 1 < (n + 11) * q * n := by
        have : 1 * q < (n + 11) * q := by gcongr; omega
        calc 1 * q * 1 < (n + 11) * q * 1 := by omega
          _ ≤ (n + 11) * q * n := by gcongr; omega
      omega
    have h4 := line_card n ((n + 11) * q * n) (Nat.sqrt q) hn (lt_of_le_of_lt h1 h3)
    have h5 : (Nat.sqrt q + 1) ^ 2 ≤ Phi n q ^ 2 := Nat.pow_le_pow_left h4 2
    unfold Phi
    exact le_of_lt (lt_of_lt_of_le h2 h5)

theorem Phi_big (n N : ℕ) (hn : 0 < n) (hN : 1 ≤ N) : N < Phi n (N ^ 2) := by
  have h3 : N ^ 2 < (n + 11) * N ^ 2 * n := by
    have hN2 : 0 < N ^ 2 := by positivity
    calc N ^ 2 = 1 * N ^ 2 * 1 := by ring
      _ < (n + 11) * N ^ 2 * 1 := by gcongr; omega
      _ ≤ (n + 11) * N ^ 2 * n := by gcongr; omega
  have := line_card n ((n + 11) * N ^ 2 * n) N hn h3
  unfold Phi; omega

/-- Upper count in even dimension. -/
theorem count_upper (k m : ℕ) (hk : 0 < k) :
    ((ball (2 * k) (m * (2 * k))).card : ℝ) ≤
      cn (2 * k) * ((2 * k : ℝ)) ^ k * (Real.sqrt m + 1 / 2) ^ (2 * k) := by
  have h := ball_card_le (2 * k) (m * (2 * k)) (by omega)
  push_cast at h
  rw [sqrt_scale_add (m : ℝ) (by positivity) k] at h
  linarith [mul_assoc (cn (2 * k)) ((2 * k : ℝ) ^ k) ((Real.sqrt m + 1 / 2) ^ (2 * k))]

/-- Lower count in even dimension. -/
theorem count_lower (k m : ℕ) (hk : 0 < k) (hm : 1 ≤ m) :
    cn (2 * k) * ((2 * k : ℝ)) ^ k * (Real.sqrt m - 1 / 2) ^ (2 * k) ≤
      ((ball (2 * k) (m * (2 * k))).card : ℝ) := by
  have hs : Real.sqrt ((2 * k : ℕ) : ℝ) / 2 ≤ Real.sqrt ((m * (2 * k) : ℕ) : ℝ) := by
    have : Real.sqrt ((2 * k : ℕ) : ℝ) ≤ Real.sqrt ((m * (2 * k) : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_mul_of_pos_left _ (by omega))
    have h0 := Real.sqrt_nonneg ((2 * k : ℕ) : ℝ)
    linarith
  have h := ball_card_ge (2 * k) (m * (2 * k)) (by omega) hs
  push_cast at h
  rw [sqrt_scale_sub (m : ℝ) (by positivity) k] at h
  linarith [mul_assoc (cn (2 * k)) ((2 * k : ℝ) ^ k) ((Real.sqrt m - 1 / 2) ^ (2 * k))]

/-- Upper count in even dimension, real form. -/
theorem count_upper' (k m : ℕ) (hk : 0 < k) (nR x : ℝ) (hn : (2 * k : ℝ) = nR) (hx : (m : ℝ) = x) :
    ((ball (2 * k) (m * (2 * k))).card : ℝ) ≤ cn (2 * k) * nR ^ k * (Real.sqrt x + 1 / 2) ^ (2 * k) := by
  rw [← hn, ← hx]; exact count_upper k m hk

/-- Lower count in even dimension, real form. -/
theorem count_lower' (k m : ℕ) (hk : 0 < k) (hm : 1 ≤ m) (nR x : ℝ) (hn : (2 * k : ℝ) = nR)
    (hx : (m : ℝ) = x) :
    cn (2 * k) * nR ^ k * (Real.sqrt x - 1 / 2) ^ (2 * k) ≤ ((ball (2 * k) (m * (2 * k))).card : ℝ) := by
  rw [← hn, ← hx]; exact count_lower k m hk hm

theorem qmin_pos (n : ℕ) : 1 ≤ qmin n := by
  have h := qmin_ge n
  have h1 : (0 : ℝ) < 262144 * ((n : ℝ) + 11) ^ 7 := by positivity
  have h2 : (0 : ℝ) < ((qmin n : ℕ) : ℝ) := pos_of_cube_ge h1 h
  have : 0 < qmin n := by exact_mod_cast h2
  omega


/-- The base scale: `Φ_100(q_min 100) ≤ e^1158`. -/
theorem Phi_base : ((Phi 100 (qmin 100) : ℕ) : ℝ) ≤ Real.exp 1158 := by
  have h1 := count_upper' 50 (111 * qmin 100) (by norm_num) 100 (111 * ((qmin 100 : ℕ) : ℝ))
    (by norm_num) (by push_cast; ring)
  have h2 := cn_mul_le 50
  have e100 : ((2 * 50 : ℕ) : ℝ) = 100 := by norm_num
  rw [e100] at h2
  have hb := base_numeric ((qmin 100 : ℕ) : ℝ) qmin_100
  have hs0 : 0 ≤ (Real.sqrt (111 * ((qmin 100 : ℕ) : ℝ)) + 1 / 2) ^ (2 * 50) := by positivity
  have h3 := mul_le_mul_of_nonneg_right h2 hs0
  have hPhi : Phi 100 (qmin 100) = (ball (2 * 50) (111 * qmin 100 * (2 * 50))).card := rfl
  rw [hPhi]
  exact h1.trans (h3.trans hb)

/-- The scale choice. -/
theorem scale_choice (N : ℕ) (hN : Real.exp 1158 ≤ N) :
    ∃ k q : ℕ, 50 ≤ k ∧ 1 ≤ q ∧ qmin (2 * k) ≤ q ∧ Phi (2 * k) q ≤ N ∧
      N < Phi (2 * k) (q + 1) ∧ N < Phi (2 * (k + 1)) (qmin (2 * (k + 1))) := by
  have hNbig : (100 : ℝ) ≤ N := le_trans (by
    have := Real.add_one_le_exp (1158 : ℝ); linarith) hN
  have h100N : 100 ≤ N := by exact_mod_cast hNbig
  let P : ℕ → Prop := fun n => Even n ∧ 100 ≤ n ∧ Phi n (qmin n) ≤ N
  have hP100 : P 100 := ⟨by decide, le_rfl, by exact_mod_cast Phi_base.trans hN⟩
  set n := Nat.findGreatest P N with hn_def
  have hPn : P n := Nat.findGreatest_spec h100N hP100
  obtain ⟨hev, hn100, hΦn⟩ := hPn
  have hnext : N < Phi (n + 2) (qmin (n + 2)) := by
    by_contra hcon
    push Not at hcon
    have hP2 : P (n + 2) := ⟨hev.add (by decide), by omega, hcon⟩
    by_cases h : n + 2 ≤ N
    · exact Nat.findGreatest_is_greatest (by omega) h hP2
    · have h3 := Phi_ge3 (n + 2) (qmin (n + 2)) (by omega) (qmin_pos _)
      have h4 : n + 2 < 3 ^ (n + 2) := Nat.lt_pow_self (by norm_num)
      omega
  obtain ⟨k, hk⟩ := hev
  have hk2 : n = 2 * k := by omega
  -- the scale parameter
  let Q : ℕ → Prop := fun q => Phi n q ≤ N
  have hn0 : 0 < n := by omega
  have hqminN : qmin n ≤ N ^ 2 := (le_Phi_sq n (qmin n) hn0).trans (Nat.pow_le_pow_left hΦn 2)
  set q := Nat.findGreatest Q (N ^ 2) with hq_def
  have hQq : Phi n q ≤ N := Nat.findGreatest_spec (P := Q) hqminN hΦn
  have hqge : qmin n ≤ q := Nat.le_findGreatest (P := Q) hqminN hΦn
  have hq1 : 1 ≤ q := (qmin_pos n).trans hqge
  have hqlt : q < N ^ 2 := by
    have hle : q ≤ N ^ 2 := Nat.findGreatest_le _
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso; rw [h] at hQq; exact absurd hQq (not_le.mpr (Phi_big n N hn0 (by omega)))
  have hqnext : N < Phi n (q + 1) := by
    have := Nat.findGreatest_is_greatest (P := Q) (n := N ^ 2) (k := q + 1) (by omega) (by omega)
    exact not_le.mp this
  rw [hk2] at hqge hQq hqnext hnext
  refine ⟨k, q, by omega, hq1, hqge, hQq, hqnext, ?_⟩
  rw [show 2 * (k + 1) = 2 * k + 2 by ring]; exact hnext

end DiscreteEntropy.ThinShell
