/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.Information
import DiscreteEntropy.IndexedSumIngleton

/-! The universal sum-Ingleton theorem, specialized to identical
auxiliary pairs and the literal fifteen-coordinate cone. -/
noncomputable section
open scoped Classical
namespace DiscreteEntropy.GMMCone

def error : (Fin 15 → ℝ) →L[ℝ] ℝ := penaltyA + penaltyB
def total : (Fin 15 → ℝ) →L[ℝ] ℝ := entropyCoordinate Finset.univ
def principal : (Fin 15 → ℝ) →L[ℝ] ℝ := mutualInformation {0} {1}

theorem indexed_cmi (h : Fin 15 → ℝ) (s t u : Coordinate) :
    Indexed.conditionalMutualInfo (decode15 h) s t u =
      conditionalMutualInformation s t u h := by
  simp only [Indexed.conditionalMutualInfo, conditionalMutualInformation,
    add_apply, sub_apply, entropyCoordinate_apply]
  have hi : (fun a b : Fin 4 => Classical.propDecidable (a = b)) =
      instDecidableEqFin 4 := Subsingleton.elim _ _
  simp (config := { instances := true }) only [hi]

theorem cmi_empty (h : Fin 15 → ℝ) (s t : Coordinate) :
    conditionalMutualInformation s t ∅ h = mutualInformation s t h := by
  simp [conditionalMutualInformation, mutualInformation, entropyCoordinate]

theorem cmi_symm (h : Fin 15 → ℝ) (s t u : Coordinate) :
    conditionalMutualInformation s t u h = conditionalMutualInformation t s u h := by
  simp only [conditionalMutualInformation, add_apply, sub_apply, Finset.union_comm]
  ring

theorem indexed_ing (h : Fin 15 → ℝ) :
    Indexed.SumIngleton.Ing (decode15 h) {0} {1} {2} {3} = -deficit h := by
  simp only [Indexed.SumIngleton.Ing, indexed_cmi, cmi_empty, deficit, sub_apply]
  ring

theorem indexed_error (h : Fin 15 → ℝ) :
    Indexed.SumIngleton.Star (decode15 h) {0} {1} {2} +
      Indexed.SumIngleton.Star (decode15 h) {0} {1} {3} = error h := by
  simp only [Indexed.SumIngleton.Star, indexed_cmi, error, penaltyA, penaltyB, add_apply]
  rw [cmi_symm h {0} {2} {1}, cmi_symm h {1} {2} {0},
    cmi_symm h {0} {3} {1}, cmi_symm h {1} {3} {0}]

theorem logarithmic_upper {h : Fin 15 → ℝ} (hh : h ∈ AlmostEntropicCone) :
    2 * deficit h ≤ 5 * error h * Real.log (Real.exp 1 + principal h / error h) := by
  have ha : decode15 h ∈ Indexed.AlmostEntropic (Fin 4) := by
    simpa only [Indexed.almostEntropic_fin4_eq] using (decode15_mem_iff h).mpr hh
  have hi := Indexed.SumIngleton.logarithmic_bound ha {0} {1} {2} {3} {2} {3}
  rw [indexed_ing, indexed_error, indexed_cmi, cmi_empty] at hi
  change -(5 * error h * Real.log (Real.exp 1 + principal h / error h)) ≤
    -deficit h + -deficit h at hi
  linarith

theorem deficit_nonpos_of_error_zero {h : Fin 15 → ℝ}
    (hh : h ∈ AlmostEntropicCone) (he : error h = 0) : deficit h ≤ 0 := by
  have hi := logarithmic_upper hh
  rw [he, mul_zero, zero_mul] at hi
  linarith

theorem error_nonneg {h : Fin 15 → ℝ} (hh : h ∈ AlmostEntropicCone) : 0 ≤ error h :=
  add_nonneg (penaltyA_nonneg hh) (penaltyB_nonneg hh)

theorem entropy_bounds {h : Fin 15 → ℝ} (hh : h ∈ AlmostEntropicCone)
    (s : Coordinate) : 0 ≤ entropyCoordinate s h ∧ entropyCoordinate s h ≤ total h := by
  have ha := (decode15_mem_iff h).mpr hh
  simpa only [total, entropyCoordinate_apply] using
    And.intro (almostEntropic_nonneg ha s) (almostEntropic_mono ha (Finset.subset_univ s))

theorem cmi_bounds {h : Fin 15 → ℝ} (hh : h ∈ AlmostEntropicCone)
    (s t u : Coordinate) : 0 ≤ conditionalMutualInformation s t u h ∧
      conditionalMutualInformation s t u h ≤ total h := by
  refine ⟨conditionalMutualInformation_nonneg hh _ _ _, ?_⟩
  have ha := (decode15_mem_iff h).mpr hh
  have hm := almostEntropic_mono ha
    (s := t ∪ u) (t := s ∪ t ∪ u)
    (by intro i hi; simp only [Finset.mem_union] at *; tauto)
  have h1 := (entropy_bounds hh (s ∪ u)).2
  have h0 := (entropy_bounds hh u).1
  simp only [conditionalMutualInformation, sub_apply, add_apply, entropyCoordinate_apply] at *
  linarith

theorem principal_bounds {h : Fin 15 → ℝ} (hh : h ∈ AlmostEntropicCone) :
    0 ≤ principal h ∧ principal h ≤ total h := by
  simpa only [cmi_empty, principal] using cmi_bounds hh {0} {1} ∅

theorem deficit_le_principal {h : Fin 15 → ℝ} (hh : h ∈ AlmostEntropicCone) :
    deficit h ≤ principal h := by
  have ha := (cmi_bounds hh {0} {1} {2}).1
  have hb := (cmi_bounds hh {0} {1} {3}).1
  have hc := (cmi_bounds hh {2} {3} ∅).1
  rw [cmi_empty] at hc
  simp only [deficit, principal, sub_apply]
  linarith

theorem error_le_total {h : Fin 15 → ℝ} (hh : h ∈ AlmostEntropicCone) :
    error h ≤ 4 * total h := by
  have h1 := (cmi_bounds hh {2} {0} {1}).2
  have h2 := (cmi_bounds hh {2} {1} {0}).2
  have h3 := (cmi_bounds hh {3} {0} {1}).2
  have h4 := (cmi_bounds hh {3} {1} {0}).2
  simp only [error, penaltyA, penaltyB, add_apply]
  linarith

end DiscreteEntropy.GMMCone
