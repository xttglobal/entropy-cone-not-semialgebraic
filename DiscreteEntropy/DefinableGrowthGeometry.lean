/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.GMMConeLocal
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The compact maximization argument behind the definable-growth corollary.
No definability assumptions are used in the analytic part. -/
noncomputable section
open Set Filter
namespace DiscreteEntropy.Growth

structure LogarithmicSet (S : Set (Fin 2 → ℝ)) : Prop where
  compact : IsCompact S
  steep : ∀ r : ℝ, ∃ z ∈ S, 0 < z 0 ∧ r*z 0 ≤ z 1
  logarithmic : ∀ z ∈ S, 0 < z 0 →
    z 1 ≤ 10*z 0*Real.log ((Real.exp 1+1)/z 0)

def MaximalX (S : Set (Fin 2 → ℝ)) (r x : ℝ) : Prop :=
  (∃ z ∈ S, z 0 = x ∧ r*x ≤ z 1) ∧
    ∀ z ∈ S, r*z 0 ≤ z 1 → z 0 ≤ x

theorem LogarithmicSet.exists_maximal {S : Set (Fin 2 → ℝ)}
    (hS : LogarithmicSet S) (r : ℝ) : ∃ x : ℝ, 0 < x ∧ MaximalX S r x := by
  let T := S ∩ {z | r*z 0 ≤ z 1}
  have hT : IsCompact T := hS.compact.inter_right (isClosed_le (by fun_prop) (by fun_prop))
  obtain ⟨z, hz, hx, hr⟩ := hS.steep r
  obtain ⟨w, hw, hmax⟩ := hT.exists_isMaxOn (f := fun z => z 0) ⟨z, hz, hr⟩ (by fun_prop)
  refine ⟨w 0, hx.trans_le (hmax ⟨hz, hr⟩), ⟨w, hw.1, rfl, hw.2⟩, ?_⟩
  intro u hu hur
  exact hmax ⟨hu, hur⟩

def maxX {S : Set (Fin 2 → ℝ)} (hS : LogarithmicSet S) (r : ℝ) : ℝ :=
  (hS.exists_maximal r).choose

theorem maxX_pos {S : Set (Fin 2 → ℝ)} (hS : LogarithmicSet S) (r : ℝ) :
    0 < maxX hS r := (hS.exists_maximal r).choose_spec.1

theorem maxX_spec {S : Set (Fin 2 → ℝ)} (hS : LogarithmicSet S) (r : ℝ) :
    MaximalX S r (maxX hS r) := (hS.exists_maximal r).choose_spec.2

theorem maximalX_iff {S : Set (Fin 2 → ℝ)} (hS : LogarithmicSet S) (r x : ℝ) :
    MaximalX S r x ↔ x = maxX hS r := by
  constructor
  · intro hx
    obtain ⟨z, hz, hzx, hrz⟩ := hx.1
    obtain ⟨w, hw, hwx, hrw⟩ := (maxX_spec hS r).1
    apply le_antisymm
    · have h := (maxX_spec hS r).2 z hz (hzx ▸ hrz)
      rwa [hzx] at h
    · have h := hx.2 w hw (hwx ▸ hrw)
      rwa [hwx] at h
  · rintro rfl
    exact maxX_spec hS r

def growth {S : Set (Fin 2 → ℝ)} (hS : LogarithmicSet S) (r : ℝ) : ℝ :=
  (maxX hS r)⁻¹

theorem growth_pos {S : Set (Fin 2 → ℝ)} (hS : LogarithmicSet S) (r : ℝ) :
    0 < growth hS r := inv_pos.mpr (maxX_pos hS r)

/-- In fact the exponential estimate holds at every real argument. -/
theorem exponential_lower {S : Set (Fin 2 → ℝ)} (hS : LogarithmicSet S) (r : ℝ) :
    Real.exp (r/10)/(Real.exp 1+1) ≤ growth hS r := by
  obtain ⟨z, hz, he, hr⟩ := (maxX_spec hS r).1
  have hx := maxX_pos hS r
  have hu := hS.logarithmic z hz (he ▸ hx)
  rw [he] at hu
  have hl : r/10 ≤ Real.log ((Real.exp 1+1)/maxX hS r) := by
    nlinarith
  have hh := (Real.le_log_iff_exp_le (by positivity)).mp hl
  rw [le_div_iff₀ hx] at hh
  change _ ≤ (maxX hS r)⁻¹
  rw [div_le_iff₀ (by positivity : 0 < Real.exp 1+1)]
  exact (le_inv_mul_iff₀ hx).mpr (by simpa only [mul_comm] using hh)

theorem exceeds_every_power {S : Set (Fin 2 → ℝ)} (hS : LogarithmicSet S)
    (N : ℕ) (R : ℝ) : ∃ r : ℝ, R ≤ r ∧ 1 ≤ r ∧ r^N < growth hS r := by
  have he := (Real.tendsto_exp_div_pow_atTop N).eventually_gt_atTop
    ((Real.exp 1+1)*10^N)
  obtain ⟨T, hT⟩ := eventually_atTop.mp he
  let t : ℝ := max 1 (max T (R/10))
  have ht1 : 1 ≤ t := le_max_left _ _
  have htT : T ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have htR : R/10 ≤ t := (le_max_right _ _).trans (le_max_right _ _)
  have ht : 0 < t := by linarith
  have h := (lt_div_iff₀ (pow_pos ht N)).mp (hT t htT)
  have hp : (10*t)^N < Real.exp t/(Real.exp 1+1) := by
    rw [lt_div_iff₀ (by positivity : 0 < Real.exp 1+1), mul_pow]
    nlinarith
  have hb := exponential_lower hS (10*t)
  rw [show 10*t/10 = t by ring] at hb
  exact ⟨10*t, by linarith, by linarith, hp.trans_le hb⟩

theorem cone_projection : LogarithmicSet GMMCone.projection where
  compact := GMMCone.isCompact_projection
  steep r := by
    obtain ⟨z, hz, hx, _, _, _, hr⟩ := GMMCone.steep_projection r 1 zero_lt_one
    exact ⟨z, hz, hx, hr.le⟩
  logarithmic := fun _ hz hx => GMMCone.logarithmic_projection hz hx

theorem local_projection {a : Fin 15 → ℝ} (ha : a ∈ AlmostEntropicCone)
    (he : GMMCone.error a = 0) (hd : deficit a = 0) {r : ℝ} (hr : 0 < r) :
    LogarithmicSet (GMMCone.localProjection a r) where
  compact := GMMCone.isCompact_localProjection a r
  steep L := by
    obtain ⟨z, hz, hx, _, _, _, hL⟩ := GMMCone.local_steep ha he hd hr L 1 zero_lt_one
    exact ⟨z, hz, hx, hL.le⟩
  logarithmic := fun _ hz hx => GMMCone.local_logarithmic hz hx

end DiscreteEntropy.Growth
