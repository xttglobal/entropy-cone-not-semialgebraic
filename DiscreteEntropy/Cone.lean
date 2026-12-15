/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.Products
import DiscreteEntropy.Thinning

/-! The actual almost-entropic closure is a convex cone. Real scaling is
proved by common-tag dilution of independent copies, with vanishing tag entropy. -/
noncomputable section
open scoped BigOperators Classical Topology
open Filter

namespace DiscreteEntropy

def realScalingSequence (x : Profile) (c : ℝ) (N n : ℕ) : Profile :=
  dilutedProfile (c / ((n + N + 1 : ℕ) : ℝ)) ((n + N + 1) • x)

theorem tendsto_realScalingSequence (x : Profile) (hx0 : x ∅ = 0) (c : ℝ) (N : ℕ) :
    Tendsto (realScalingSequence x c N) atTop (𝓝 (c • x)) := by
  have hQ : Tendsto (fun n : ℕ => c / ((n + N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    exact (tendsto_const_div_atTop_nhds_zero_nat c).comp
      ((tendsto_add_atTop_nat 1).comp (tendsto_add_atTop_nat N))
  have hB : Tendsto (fun n : ℕ => binaryEntropy (c / ((n + N + 1 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    simpa only [binaryEntropy_zero, Function.comp_def] using
      (continuous_binaryEntropy.tendsto 0).comp hQ
  apply tendsto_pi_nhds.mpr
  intro s
  by_cases hs : s.Nonempty
  · have he : (fun n => realScalingSequence x c N n s) =
        (fun n => binaryEntropy (c / ((n + N + 1 : ℕ) : ℝ)) + c * x s) := by
      funext n
      have hm : ((n + N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [realScalingSequence, dilutedProfile, if_pos hs, Pi.smul_apply,
        nsmul_eq_mul]
      rw [← mul_assoc, div_mul_cancel₀ _ hm]
    rw [he]
    simpa only [Pi.smul_apply, smul_eq_mul, zero_add] using hB.add
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => c * x s) atTop (𝓝 (c * x s)))
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp only [realScalingSequence, dilutedProfile, Pi.smul_apply,
      smul_eq_mul, he, hx0, mul_zero]
    exact tendsto_const_nhds

/-- Diluted independent copies approximate an arbitrary nonnegative real multiple. -/
theorem entropic_real_smul_mem_almostEntropic {x : Profile} (hx : x ∈ Entropic)
    {c : ℝ} (hc : 0 ≤ c) : c • x ∈ AlmostEntropic := by
  obtain ⟨N, hN⟩ := exists_nat_ge c
  have hmem : ∀ n, realScalingSequence x c N n ∈ AlmostEntropic := by
    intro n
    have hm : 0 < ((n + N + 1 : ℕ) : ℝ) := by positivity
    have hbound : c ≤ ((n + N + 1 : ℕ) : ℝ) := by
      apply hN.trans
      exact_mod_cast (show N ≤ n + N + 1 by omega)
    exact entropic_subset_almostEntropic (dilutedProfile_mem_entropic
      (entropic_nsmul hx _) _ (div_nonneg hc hm.le) ((div_le_one hm).mpr hbound))
  exact isClosed_almostEntropic.mem_of_tendsto
    (tendsto_realScalingSequence x
      (almostEntropic_empty (entropic_subset_almostEntropic hx)) c N)
    (Eventually.of_forall hmem)

theorem almostEntropic_real_smul {x : Profile} (hx : x ∈ AlmostEntropic)
    {c : ℝ} (hc : 0 ≤ c) : c • x ∈ AlmostEntropic := by
  have hs : Entropic ⊆ (fun y : Profile => c • y) ⁻¹' AlmostEntropic := by
    intro y hy
    exact entropic_real_smul_mem_almostEntropic hy hc
  have hcont : Continuous (fun y : Profile => c • y) := by fun_prop
  exact (closure_minimal hs (isClosed_almostEntropic.preimage hcont)) hx

theorem convex_almostEntropic : Convex ℝ AlmostEntropic := by
  intro x hx y hy a b ha hb hab
  exact almostEntropic_add (almostEntropic_real_smul hx ha) (almostEntropic_real_smul hy hb)

end DiscreteEntropy
