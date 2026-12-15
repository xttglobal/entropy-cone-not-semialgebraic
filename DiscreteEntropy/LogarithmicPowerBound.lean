/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! A logarithmic upper gives every near-linear integer-power upper. -/
noncomputable section
namespace DiscreteEntropy

theorem logarithmic_power_bound (n : ℕ) {x y : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 ≤ y)
    (hupper : y ≤ 10*x*Real.log ((Real.exp 1+1)/x)) :
    y^(n+2) ≤ (10^(n+2)*(Nat.factorial (n+2) : ℝ)*(Real.exp 1+1))*x^(n+1) := by
  let a : ℝ := Real.exp 1+1
  have ha : 1 < a := by dsimp [a]; linarith [Real.exp_pos 1]
  have hz : 1 ≤ a/x := (le_div_iff₀ hx).mpr (by linarith)
  have hlog : 0 ≤ Real.log (a/x) := Real.log_nonneg hz
  have hf : (0 : ℝ) < Nat.factorial (n+2) := by positivity
  have hb := Real.pow_div_factorial_le_exp (Real.log (a/x)) hlog (n+2)
  rw [Real.exp_log (by positivity : 0 < a/x)] at hb
  have hb' : Real.log (a/x)^(n+2) ≤ (a/x)*(Nat.factorial (n+2) : ℝ) :=
    (div_le_iff₀ hf).mp hb
  calc
    y^(n+2) ≤ (10*x*Real.log (a/x))^(n+2) := pow_le_pow_left₀ hy hupper _
    _ = (10*x)^(n+2)*Real.log (a/x)^(n+2) := mul_pow _ _ _
    _ ≤ (10*x)^(n+2)*((a/x)*(Nat.factorial (n+2) : ℝ)) :=
      mul_le_mul_of_nonneg_left hb' (by positivity)
    _ = (10^(n+2)*(Nat.factorial (n+2) : ℝ)*(Real.exp 1+1))*x^(n+1) := by
      rw [mul_pow, show n+2=(n+1)+1 by omega, pow_succ x]
      dsimp [a]
      field_simp

end DiscreteEntropy
