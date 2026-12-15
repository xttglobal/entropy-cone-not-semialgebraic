/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.InducedMatchingSharpStability

/-! Thin-shell lower bound, assembly step. From a witness supplier at every scale
`N ≥ e^1158` with density `e^-24 (log N)^(-7/3)` and `δ = 1/5`, the literal finite-law
modulus `Stability.modulus` satisfies

  `ε (0.4 L - (119/15) log L - 82) / ((7/3) log L + 24) ≤ modulus ε`, `L = log (1/ε)`,

for every `0 < ε ≤ e^-1200`. The supplier itself is proved in `ThinShellSupplier`. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical
namespace DiscreteEntropy.ThinShell
open Foundations.Entropy Foundations.Entropy.FiniteLaw RSPalette RSUniform GMMCone Stability
open DiscreteEntropy.InducedMatching

/-- The density of the thin-shell witnesses at scale `N`: `e^-24 (log N)^(-7/3)`. -/
def thinAlpha (N : ℕ) : ℝ := Real.exp (-24) / (Real.log (N : ℝ)) ^ ((7 : ℝ) / 3)

/-- Witnesses at every scale `N ≥ e^1158`, with `δ = 1/5` and density `thinAlpha N`. -/
def ThinShellSupplier : Prop :=
  ∀ N : ℕ, Real.exp 1158 ≤ (N : ℝ) → Nonempty (Witness N (thinAlpha N) (1 / 5))

/-- One witness at scale `N` with `N ε log 2 ≤ α log(1/α)` bounds the modulus. -/
theorem modulus_ge_of_witness {N : ℕ} {α δ ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hN : 1 ≤ N)
    (W : Witness N α δ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hεN : (N : ℝ) * ε * Real.log 2 ≤ α * Real.log α⁻¹) :
    ε * (2 * δ * Real.log (N : ℝ) - 3 * Real.log α⁻¹) / Real.log α⁻¹ ≤ modulus ε := by
  set t := Real.log α⁻¹ with ht_def
  have ht : 0 < t := Real.log_pos ((one_lt_inv₀ hα).mpr hα1)
  obtain ⟨β, p, he, hD, hM⟩ := witness_law hα hN W
  have hpad : principal (encode15 (entropyProfile p)) ≤ t / ε := by
    refine hM.trans ?_
    rw [div_le_div_iff₀ hα hε]
    linarith
  obtain ⟨γ, q, hqe, hqD, hqM⟩ := exists_principal_adjustment p (t / ε) hpad
  have hMpos : 0 < principal (encode15 (entropyProfile q)) := by rw [hqM]; positivity
  have hbdd : BddAbove (ratios ε) :=
    ⟨10 * ε * Real.log ((Real.exp 1 + 1) / ε), ratios_upper ε hε hε1⟩
  obtain ⟨r, hr⟩ := entropyProfile_mem_entropic q
  have hmem : deficit (encode15 (entropyProfile q)) / principal (encode15 (entropyProfile q)) ∈
      ratios ε := by
    refine ⟨r, ?_, ?_, ?_⟩
    · rwa [hr]
    · intro i
      rw [hr, hqe i, hqM]
      have hid : ε * (t / ε) = t := by field_simp
      rw [hid]
      exact he i
    · rw [hr]
  refine le_trans ?_ (le_csSup hbdd hmem)
  rw [hqD, hqM, le_div_iff₀ (by positivity : 0 < t / ε)]
  have hid : ε * (2 * δ * Real.log (N : ℝ) - 3 * t) / t * (t / ε) =
      2 * δ * Real.log (N : ℝ) - 3 * t := by
    field_simp
  rw [hid]
  exact hD

theorem log_1200_le : Real.log 1200 ≤ 7.1 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_d9.le
  have h7 : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
  have h01 : (1.1 : ℝ) ≤ Real.exp 0.1 := by
    have := Real.add_one_le_exp (0.1 : ℝ); linarith
  have hsplit : Real.exp 7.1 = Real.exp 7 * Real.exp 0.1 := by
    rw [← Real.exp_add]; norm_num
  have hp : (2.7182818283 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) h1 7
  rw [hsplit, h7]
  nlinarith [hp, h01, pow_pos (Real.exp_pos 1) 7]

/-- The scale-choice inequality: `L - (7/3) log L - 24 ≥ 1159` for `L ≥ 1200`. -/
theorem scale_room (L : ℝ) (hL : 1200 ≤ L) :
    1159 ≤ L - ((7 : ℝ) / 3 * Real.log L + 24) := by
  have hL0 : 0 < L := by linarith
  have h1 := Real.log_le_sub_one_of_pos (show 0 < L / 1200 by positivity)
  rw [Real.log_div hL0.ne' (by norm_num)] at h1
  have h2 := log_1200_le
  nlinarith

/-- **Theorem D1' (assembly).** Under the thin-shell supplier, the literal modulus obeys the
larger-scale bound for every `0 < ε ≤ e^-1200`. -/
theorem modulus_lower_of_thin_shell_supplier (hS : ThinShellSupplier) (ε : ℝ) (hε : 0 < ε)
    (hsmall : ε ≤ Real.exp (-1200)) :
    ε * (0.4 * Real.log ε⁻¹ - (119 / 15) * Real.log (Real.log ε⁻¹) - 82) /
      ((7 / 3) * Real.log (Real.log ε⁻¹) + 24) ≤ modulus ε := by
  set L := Real.log ε⁻¹ with hL_def
  have hεinv : 0 < ε⁻¹ := inv_pos.mpr hε
  have hL : 1200 ≤ L := by
    have hh := Real.log_le_log hε hsmall
    rw [Real.log_exp] at hh
    rw [hL_def, Real.log_inv]
    linarith
  have hε1 : ε ≤ 1 := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hL0 : 0 < L := by linarith
  set τ := (7 : ℝ) / 3 * Real.log L + 24 with hτ_def
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  have hτ : 24 < τ := by rw [hτ_def]; nlinarith
  have hroom := scale_room L hL
  set x := Real.exp (L - τ) with hx_def
  have hx1 : Real.exp 1159 ≤ x := Real.exp_le_exp.mpr hroom
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  set N := ⌊x⌋₊ with hN_def
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0
  have hxN : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hbig : (2 : ℝ) ≤ Real.exp 1159 := by linarith [Real.add_one_le_exp (1159 : ℝ)]
  have hNhalf : x / 2 ≤ (N : ℝ) := by linarith
  have h1158 : Real.exp 1158 ≤ (N : ℝ) := by
    have he : Real.exp 1159 = Real.exp 1158 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have : Real.exp 1158 * 2 ≤ Real.exp 1159 := by
      rw [he]; exact mul_le_mul_of_nonneg_left he1 (Real.exp_pos _).le
    linarith
  have hN1R : (1 : ℝ) ≤ N := le_trans (Real.one_le_exp (by norm_num)) h1158
  have hN1 : 1 ≤ N := by exact_mod_cast hN1R
  have hN0 : (0 : ℝ) < N := by linarith
  -- logarithms of the scale
  have hlogN_up : Real.log (N : ℝ) ≤ L - τ := by
    have := Real.log_le_log hN0 hNx
    rwa [hx_def, Real.log_exp] at this
  have hlogN_lo : L - τ - Real.log 2 ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (by positivity) hNhalf
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h
    exact h
  have hlogN_big : 1158 ≤ Real.log (N : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) h1158
    rwa [Real.log_exp] at this
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  -- the density and its logarithm
  set α := thinAlpha N with hα_def
  have hα0 : 0 < α := by rw [hα_def, thinAlpha]; positivity
  have hloglog : Real.log (Real.log (N : ℝ)) ≤ Real.log L :=
    Real.log_le_log hlogN_pos (by linarith)
  have hloglog0 : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg (by linarith)
  have ht_eq : Real.log α⁻¹ = (7 : ℝ) / 3 * Real.log (Real.log (N : ℝ)) + 24 := by
    rw [hα_def, thinAlpha, inv_div, Real.log_div (by positivity) (Real.exp_pos _).ne',
      Real.log_rpow hlogN_pos, Real.log_exp]
    ring
  set t := Real.log α⁻¹ with ht_def
  have ht_le : t ≤ τ := by rw [ht_eq, hτ_def]; nlinarith
  have ht_ge : 24 ≤ t := by rw [ht_eq]; nlinarith
  have hαexp : α = Real.exp (-t) := by
    rw [ht_def, Real.log_inv, neg_neg, Real.exp_log hα0]
  have hα1 : α < 1 := by
    rw [hαexp, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hlog2 : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hlog2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hNε : (N : ℝ) * ε ≤ α := by
    have hxε : x * ε = Real.exp (-τ) := by
      have hexpL : Real.exp L = ε⁻¹ := Real.exp_log hεinv
      rw [hx_def, Real.exp_sub, hexpL, Real.exp_neg]
      field_simp
    calc (N : ℝ) * ε ≤ x * ε := mul_le_mul_of_nonneg_right hNx hε.le
      _ = Real.exp (-τ) := hxε
      _ ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
      _ = α := hαexp.symm
  have hhyp : (N : ℝ) * ε * Real.log 2 ≤ α * t := by
    have h0 : 0 ≤ (N : ℝ) * ε := by positivity
    calc (N : ℝ) * ε * Real.log 2 ≤ α * 1 := mul_le_mul hNε hlog2 hlog2' hα0.le
      _ ≤ α * t := mul_le_mul_of_nonneg_left (by linarith) hα0.le
  obtain ⟨W⟩ := hS N h1158
  have hmain := modulus_ge_of_witness hα0 hα1 hN1 W hε hε1 hhyp
  refine le_trans ?_ hmain
  -- compare the two explicit expressions
  have ht0 : 0 < t := by linarith
  have hτ0 : 0 < τ := by linarith
  have hnum : (0.4 : ℝ) * L - (119 / 15) * Real.log L - 82 = 0.4 * (L - τ) - 3 * τ - 0.4 := by
    rw [hτ_def]; ring
  have hden : (7 / 3 : ℝ) * Real.log L + 24 = τ := by rw [hτ_def]
  rw [hnum]
  change ε * (0.4 * (L - τ) - 3 * τ - 0.4) / τ ≤ ε * (2 * (1 / 5) * Real.log (N : ℝ) - 3 * t) / t
  have hδ : (2 : ℝ) * (1 / 5) = 0.4 := by norm_num
  rw [div_le_div_iff₀ hτ0 ht0]
  -- ε (0.4(L-τ) - 3τ - 0.4) t ≤ ε (0.4 log N - 3t) τ
  have key : (0.4 * (L - τ) - 3 * τ - 0.4) * t ≤ (2 * (1 / 5) * Real.log (N : ℝ) - 3 * t) * τ := by
    rw [hδ]
    have hA : 0.4 * (L - τ) - 0.4 ≤ 0.4 * Real.log (N : ℝ) := by nlinarith
    have hB : 0.4 * Real.log (N : ℝ) * t ≤ 0.4 * Real.log (N : ℝ) * τ :=
      mul_le_mul_of_nonneg_left ht_le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hA ht0.le]
  have := mul_le_mul_of_nonneg_left key hε.le
  nlinarith [this]

end DiscreteEntropy.ThinShell
