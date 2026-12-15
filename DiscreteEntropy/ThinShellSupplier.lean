/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.ThinShellCountIneq

/-! Thin-shell witnesses: a `Witness N (e^-24 (log N)^(-7/3)) (1/5)` at EVERY integer scale `N ≥ e^1158`, and with it
the thin-shell lower bound on the literal modulus, with no hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open scoped Classical
namespace DiscreteEntropy.ThinShell
open DiscreteEntropy.InducedMatching

/-- **Thin-shell witnesses at every scale.** -/
theorem thin_shell_supplier : ThinShellSupplier := by
  intro N hN
  obtain ⟨k, q, hk50, hq1, hqge, hQq, hqnext, hnext⟩ := scale_choice N hN
  have hk0 : 0 < k := by omega
  obtain ⟨nR, hnR⟩ : ∃ x : ℝ, (2 * k : ℝ) = x := ⟨_, rfl⟩
  have hnR100 : (100 : ℝ) ≤ nR := by
    have : (50 : ℝ) ≤ k := by exact_mod_cast hk50
    linarith
  have hq3 := real_q3 k q hqge nR hnR
  have hNup := N_upper k q N hk0 hqnext nR hnR
  have hlogN := logN_ge k q N hk0 hq1 hQq nR hnR
  have hqmax := q_max k q N hk50 hq1 hQq hnext nR hnR
  have hαq := alpha_q N q nR hnR100 hlogN hqmax
  exact witness_of_counts (2 * k) q N (by omega) hq1 (thinAlpha N) hQq
    (dens_ineq k q N hk0 hq1 nR hnR hnR100 hq3 hNup hαq)
    (col_ineq k q N hk0 hq1 nR hnR hnR100 hq3 hNup)

/-- **The thin-shell lower bound, unconditionally.** For every `0 < ε ≤ e^-1200`, with `L = log (1/ε)`,
the literal finite-law stability modulus satisfies
`ε (0.4 L - (119/15) log L - 82) / ((7/3) log L + 24) ≤ modulus ε`. -/
theorem modulus_lower_thin_shell (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ Real.exp (-1200)) :
    ε * (0.4 * Real.log ε⁻¹ - (119 / 15) * Real.log (Real.log ε⁻¹) - 82) /
      ((7 / 3) * Real.log (Real.log ε⁻¹) + 24) ≤ Stability.modulus ε :=
  modulus_lower_of_thin_shell_supplier thin_shell_supplier ε hε hsmall

end DiscreteEntropy.ThinShell
