/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.NearLinearObstruction

/-! A compact-set version of the near-linear frontier obstruction.
Vertical fibre maxima turn points of the set into frontier witnesses; no
convexity, fibre interval property, or chosen boundary parametrization is used. -/

noncomputable section
namespace DiscreteEntropy

/-- A highest point of a vertical fibre cannot be an interior point. -/
theorem vertical_fibre_max_mem_frontier {S : Set (Fin 2 → ℝ)}
    {w : Fin 2 → ℝ} (hw : w ∈ S)
    (hmax : ∀ z ∈ S, z 0 = w 0 → z 1 ≤ w 1) : w ∈ frontier S := by
  apply (mem_frontier_iff_notMem_interior hw).2
  intro hint
  have hopen : IsOpen {t : ℝ | ![w 0, w 1 + t] ∈ interior S} :=
    isOpen_interior.preimage (by fun_prop)
  have hzero : (0 : ℝ) ∈ {t : ℝ | ![w 0, w 1 + t] ∈ interior S} := by
    have he : ![w 0, w 1 + 0] = w := by
      ext i
      fin_cases i <;> simp
    simpa only [Set.mem_setOf_eq, he] using hint
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  have ht : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    have hp : 0 ≤ ε / 2 := by positivity
    rw [sub_zero, abs_of_nonneg hp]
    linarith
  have hpoint : ![w 0, w 1 + ε / 2] ∈ S := interior_subset (hball ht)
  have hle := hmax ![w 0, w 1 + ε / 2] hpoint (by simp)
  change w 1 + ε / 2 ≤ w 1 at hle
  linarith

/-- Compactness supplies a frontier point above any point in the same fibre. -/
theorem IsCompact.exists_vertical_fibre_frontier {S : Set (Fin 2 → ℝ)}
    (hS : IsCompact S) {z : Fin 2 → ℝ} (hz : z ∈ S) :
    ∃ w ∈ S, w ∈ frontier S ∧ w 0 = z 0 ∧ z 1 ≤ w 1 := by
  let T : Set (Fin 2 → ℝ) := S ∩ {w | w 0 = z 0}
  have hT : IsCompact T := hS.inter_right (isClosed_eq (by fun_prop) continuous_const)
  have hzT : z ∈ T := ⟨hz, rfl⟩
  obtain ⟨w, hw, hmax⟩ := hT.exists_isMaxOn (f := fun v => v 1) ⟨z, hzT⟩ (by fun_prop)
  have hw0 : w 0 = z 0 := hw.2
  refine ⟨w, hw.1, vertical_fibre_max_mem_frontier hw.1 ?_, hw0, hmax hzT⟩
  intro v hv hv0
  exact hmax ⟨hv, hv0.trans hw0⟩

/-- Integer-power bounds on a compact set and steep ratios witnessed in the
set suffice; the witnesses need not already lie on its frontier. -/
theorem not_semialgebraic_of_compact_near_linear {S : Set (Fin 2 → ℝ)}
    (hS : IsCompact S) (hheight : ∀ z ∈ S, z 1 ≤ 1)
    (hupper : ∀ n : ℕ, ∃ K δ : ℝ, 0 < δ ∧
      ∀ z ∈ S, 0 < z 0 → z 0 < δ → z 0 ≤ z 1 → z 1 ≤ 1 →
        z 1 ^ (n + 2) ≤ K * z 0 ^ (n + 1))
    (hlower : ∀ L δ : ℝ, 0 < δ → ∃ z ∈ S,
      0 < z 0 ∧ z 0 < δ ∧ z 0 ≤ z 1 ∧ z 1 ≤ 1 ∧ L * z 0 < z 1) :
    ¬ Entropy.IsSemialgebraic S := by
  apply not_semialgebraic_of_near_linear_frontier
  · intro n
    obtain ⟨K, δ, hδ, hup⟩ := hupper n
    refine ⟨K, δ, hδ, ?_⟩
    intro z hz
    have hzS : z ∈ S := by
      have hc := frontier_subset_closure hz
      rwa [hS.isClosed.closure_eq] at hc
    exact hup z hzS
  · intro L δ hδ
    obtain ⟨z, hz, hx, hsmall, hxy, _, hlarge⟩ := hlower L δ hδ
    obtain ⟨w, hw, hfront, hw0, hzw⟩ := IsCompact.exists_vertical_fibre_frontier hS hz
    refine ⟨w, hfront, ?_, ?_, ?_, hheight w hw, ?_⟩
    · rwa [hw0]
    · rwa [hw0]
    · rw [hw0]
      exact hxy.trans hzw
    · rw [hw0]
      exact hlarge.trans_le hzw

end DiscreteEntropy
