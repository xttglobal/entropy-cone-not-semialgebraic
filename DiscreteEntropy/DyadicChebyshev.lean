/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.EntropyPolygonUpper
import Mathlib.Data.Nat.Log

/-! Elementary dyadic Chebyshev amplification. Bounded inputs remain
bounded; a small excess over one is amplified with controlled degree. -/
noncomputable section
open scoped BigOperators Classical
open MvPolynomial
namespace DiscreteEntropy.Approximation.Chebyshev

def amp : ℕ → ℝ → ℝ
  | 0,x => x
  | n+1,x => 2*(amp n x)^2-1

theorem amp_interval (n : ℕ) (x : ℝ) (hx : -1 ≤ x ∧ x ≤ 1) :
    -1 ≤ amp n x ∧ amp n x ≤ 1 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    simp only [amp]
    constructor
    · nlinarith [sq_nonneg (amp n x)]
    · nlinarith [sq_nonneg (amp n x),mul_nonneg (by linarith : 0 ≤ 1-amp n x)
        (by linarith : 0 ≤ 1+amp n x)]

theorem amp_growth (n : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    1+(4 : ℝ)^n*(x-1) ≤ amp n x := by
  induction n with
  | zero => simp [amp]
  | succ n ih =>
    have hn : 0 ≤ (4 : ℝ)^n*(x-1) := mul_nonneg (by positivity) (by linarith)
    simp only [amp,pow_succ]
    nlinarith [sq_nonneg ((4 : ℝ)^n*(x-1))]

theorem amp_large (n : ℕ) (x : ℝ) (hx : 2 ≤ x) :
    (2 : ℝ)^(2^n : ℕ) ≤ amp n x := by
  induction n with
  | zero => simpa [amp] using hx
  | succ n ih =>
    have hp : (1 : ℝ) ≤ 2^(2^n : ℕ) := one_le_pow₀ (by norm_num)
    have he : (2 : ℝ)^(2^(n+1) : ℕ)=(2^(2^n : ℕ))^2 := by
      rw [pow_succ, pow_mul]
    rw [he]
    simp only [amp]
    nlinarith [sq_nonneg (amp n x-2^(2^n : ℕ))]

theorem amp_add (n m : ℕ) (x : ℝ) : amp (n+m) x=amp m (amp n x) := by
  induction m with
  | zero => simp [amp]
  | succ m ih => simp [amp,ih]

def poly {ι : Type} : ℕ → MvPolynomial ι ℝ → MvPolynomial ι ℝ
  | 0,P => P
  | n+1,P => C 2*(poly n P)^2-C 1

theorem eval_poly {ι : Type} (n : ℕ) (P : MvPolynomial ι ℝ) (x : ι → ℝ) :
    eval x (poly n P)=amp n (eval x P) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [poly,amp,ih]

theorem poly_degree {ι : Type} (n : ℕ) (P : MvPolynomial ι ℝ) :
    (poly n P).totalDegree ≤ 2^n*P.totalDegree := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    apply (totalDegree_sub _ _).trans
    apply max_le
    · apply (totalDegree_mul _ _).trans
      have hp := totalDegree_pow (poly n P) 2
      simp only [totalDegree_C,zero_add]
      calc
        _ ≤ (poly n P).totalDegree*2 := by simpa [Nat.mul_comm] using hp
        _ ≤ (2^n*P.totalDegree)*2 := Nat.mul_le_mul_right 2 ih
        _ = _ := by rw [pow_succ]; ring
    · simp

def rise (q : ℕ) : ℕ := Nat.log 2 (8*q)+1
def height (N : ℕ) : ℕ := Nat.log 2 (Nat.log 2 N+1)+1
def degreeBudget (q : ℕ) : ℕ := 64*q*(Nat.log 2 (24*q+4)+1)

theorem rise_size (q : ℕ) (hq : 1 ≤ q) :
    8*q < 2^(rise q) ∧ 2^(rise q) ≤ 16*q := by
  have hn : 8*q ≠ 0 := by omega
  constructor
  · exact (Nat.log_lt_iff_lt_pow (by decide) hn).mp (Nat.lt_succ_self _)
  · have h := Nat.pow_log_le_self 2 hn
    dsimp [rise]
    rw [pow_succ]
    omega

theorem height_size (N : ℕ) :
    Nat.log 2 N+1 < 2^(height N) ∧ 2^(height N) ≤ 2*(Nat.log 2 N+1) := by
  have hn : Nat.log 2 N+1 ≠ 0 := by omega
  constructor
  · exact (Nat.log_lt_iff_lt_pow (by decide) hn).mp (Nat.lt_succ_self _)
  · have h := Nat.pow_log_le_self 2 hn
    dsimp [height]
    rw [pow_succ]
    omega

theorem combined_degree (q : ℕ) (hq : 1 ≤ q) :
    2^(rise q+height (24*q+4)+1) ≤ degreeBudget q := by
  have hr := (rise_size q hq).2
  have hs := (height_size (24*q+4)).2
  rw [pow_add,pow_add]
  dsimp [degreeBudget]
  nlinarith [Nat.mul_le_mul hr hs]

theorem amp_exceeds_count (q N : ℕ) (hq : 1 ≤ q) (hN : 1 ≤ N) (x : ℝ)
    (hx : 1+(64*(q : ℝ)^2)⁻¹ ≤ x) :
    (N : ℝ) < amp (rise q+height N) x := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hr : 8*(q : ℝ) < (2 : ℝ)^(rise q) := by exact_mod_cast (rise_size q hq).1
  have h4 : (4 : ℝ)^(rise q)=((2 : ℝ)^(rise q))^2 := by
    rw [← pow_mul, mul_comm (rise q) 2, pow_mul]
    norm_num
  have hinv : 0 < (64*(q : ℝ)^2)⁻¹ := by positivity
  have hg := amp_growth (rise q) x (by linarith)
  have hr2 : 64*(q : ℝ)^2 < (4 : ℝ)^(rise q) := by
    rw [h4]
    nlinarith [sq_nonneg (2^(rise q : ℕ) : ℝ)]
  have hprod : 1 ≤ (4 : ℝ)^(rise q)*(x-1) := by
    have hmul := mul_le_mul_of_nonneg_left (show (64*(q : ℝ)^2)⁻¹ ≤ x-1 by linarith)
      (show 0 ≤ (4 : ℝ)^(rise q) by positivity)
    have hh : 1 ≤ (4 : ℝ)^(rise q)*(64*(q : ℝ)^2)⁻¹ := by
      rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
      linarith
    exact hh.trans hmul
  have ha : 2 ≤ amp (rise q) x := by linarith
  have hn : N < 2^(2^(height N)) :=
    (Nat.log_lt_iff_lt_pow (by decide) (by omega : N ≠ 0)).mp
      (by have := (height_size N).1; omega)
  have hnR : (N : ℝ) < (2 : ℝ)^(2^(height N)) := by exact_mod_cast hn
  rw [amp_add]
  exact hnR.trans_le (amp_large (height N) _ ha)

end DiscreteEntropy.Approximation.Chebyshev
