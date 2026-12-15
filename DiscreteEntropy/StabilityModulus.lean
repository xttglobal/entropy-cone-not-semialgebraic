/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.StabilityEveryScale
import DiscreteEntropy.StabilityUniformUpper

/-! The literal worst-case stability modulus over actual finite joint laws.
The checked target is a two-sided bracket; no sharp equivalence is asserted. -/
noncomputable section
open Foundations.Entropy Foundations.Entropy.FiniteLaw Set
namespace DiscreteEntropy.Stability
open GMMCone

def ratios (ε : ℝ) : Set ℝ := {r | ∃ p : FiniteLaw NatTuple,
  let h := encode15 (entropyProfile p)
  0 < principal h ∧ (∀ i, errorAt i h ≤ ε*principal h) ∧ r = deficit h/principal h}

def modulus (ε : ℝ) : ℝ := sSup (ratios ε)

theorem ratios_upper (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ r ∈ ratios ε, r ≤ 10*ε*Real.log ((Real.exp 1+1)/ε) := by
  rintro r ⟨p,hM,he,rfl⟩
  exact uniform_error_upper
    (subset_closure ⟨entropyProfile p,entropyProfile_mem_entropic p,rfl⟩) ε hε hε1 hM he

/-- Literal actual finite-law suprema satisfy the two different logarithmic
orders at every sufficiently small positive error. -/
theorem modulus_bracket (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ Real.exp (-6000)) :
    ε*Real.sqrt (Real.log ε⁻¹)/36 ≤ modulus ε ∧
      modulus ε ≤ 10*ε*Real.log ((Real.exp 1+1)/ε) := by
  have hε1 : ε ≤ 1 := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hub := ratios_upper ε hε hε1
  have hbdd : BddAbove (ratios ε) := ⟨10*ε*Real.log ((Real.exp 1+1)/ε),hub⟩
  obtain ⟨α,p,hM,he,hlo⟩ := every_small_error_lower ε hε hsmall
  obtain ⟨q,hq⟩ := entropyProfile_mem_entropic p
  have hmem : deficit (encode15 (entropyProfile p))/principal (encode15 (entropyProfile p)) ∈ ratios ε := by
    refine ⟨q,?_,?_,?_⟩
    · rwa [hq]
    · intro i
      rw [hq]
      exact (he i).le
    · rw [hq]
  exact ⟨hlo.trans (le_csSup hbdd hmem),csSup_le ⟨_,hmem⟩ hub⟩

end DiscreteEntropy.Stability
