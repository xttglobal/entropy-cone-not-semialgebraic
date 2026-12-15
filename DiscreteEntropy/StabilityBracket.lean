/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.StabilityDyadicUpper
import DiscreteEntropy.ThinShellSupplier

/-! The stability bracket: the thin-shell lower bound together with the dyadic upper
bound, for the literal finite-law modulus. -/
noncomputable section
open Foundations.Entropy Foundations.Entropy.FiniteLaw Set
namespace DiscreteEntropy.Stability
open GMMCone

theorem ratios_logarithmic_upper (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ r ∈ ratios ε, r ≤ (2/Real.log 2)*ε*Real.log ε⁻¹+ε+2*ε^2 := by
  rintro r ⟨p,hM,he,rfl⟩
  exact uniform_error_logarithmic_upper
    (subset_closure ⟨entropyProfile p,entropyProfile_mem_entropic p,rfl⟩) ε hε hε1 hM he

theorem modulus_logarithmic_upper (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    modulus ε ≤ (2/Real.log 2)*ε*Real.log ε⁻¹+ε+2*ε^2 := by
  have hL : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε).mpr hε1)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 0 ≤ (2/Real.log 2)*ε*Real.log ε⁻¹ :=
    mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hl.le) hε.le) hL
  have h2 : 0 ≤ 2*ε^2 := by positivity
  exact Real.sSup_le (ratios_logarithmic_upper ε hε hε1) (by linarith)

theorem modulus_thin_shell_bracket (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ Real.exp (-1200)) :
    ε * (0.4 * Real.log ε⁻¹ - (119 / 15) * Real.log (Real.log ε⁻¹) - 82) /
        ((7 / 3) * Real.log (Real.log ε⁻¹) + 24) ≤ modulus ε ∧
      modulus ε ≤ (2/Real.log 2)*ε*Real.log ε⁻¹+ε+2*ε^2 :=
  ⟨ThinShell.modulus_lower_thin_shell ε hε hsmall,
   modulus_logarithmic_upper ε hε (hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num)))⟩

end DiscreteEntropy.Stability
