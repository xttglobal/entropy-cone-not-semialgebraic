/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.PaperGeometry

/-! Local nonsemialgebraicity at every zero-error equality point of the actual
closed entropy cone. The ambient open neighborhood need not be semialgebraic. -/
noncomputable section
open scoped Classical
open Set
namespace DiscreteEntropy.GMMCone
open PaperGeometry

theorem coordinate_bounds {h : Fin 15 → ℝ} (hh : h ∈ AlmostEntropicCone)
    (i : Fin 15) : 0 ≤ h i ∧ h i ≤ total h := by
  simpa [entropyCoordinate_apply, decode15, extend15,
    (coordinate15Equiv.symm i).property] using
    entropy_bounds hh (coordinate15Equiv.symm i).val

theorem logarithmic_of_total_le_one {h : Fin 15 → ℝ}
    (hh : h ∈ AlmostEntropicCone) (hT : total h ≤ 1) (hx : 0 < project h 0) :
    project h 1 ≤ 10 * project h 0 * Real.log ((Real.exp 1 + 1) / project h 0) := by
  change 0 < error h/4 at hx
  have he : 0 < error h := by linarith
  have hM := (principal_bounds hh).2.trans hT
  have hu := logarithmic_upper hh
  have hlog : Real.log (Real.exp 1+principal h/error h) ≤
      Real.log (Real.exp 1+1/error h) := by
    apply Real.log_le_log
    · have hm0 := (principal_bounds hh).1
      positivity
    · linarith only [div_le_div_of_nonneg_right hM he.le]
  have hlog' : Real.log (Real.exp 1+1/error h) ≤
      Real.log ((Real.exp 1+1)/(error h/4)) := by
    apply Real.log_le_log (by positivity)
    apply (le_div_iff₀ hx).mpr
    have he4 : error h ≤ 4 := (error_le_total hh).trans (by linarith)
    have hm := mul_le_mul_of_nonneg_left he4 (Real.exp_pos 1).le
    field_simp
    nlinarith [Real.exp_pos 1]
  have hs := mul_le_mul_of_nonneg_left (hlog.trans hlog')
    (show 0 ≤ 5*error h by positivity)
  simp only [project, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

def localBound (a : Fin 15 → ℝ) (r : ℝ) : ℝ := max 1 (total a + r)

def localCore (a : Fin 15 → ℝ) (r : ℝ) : Set (Fin 15 → ℝ) :=
  (AlmostEntropicCone ∩ cube a r) ∩ {h | 0 ≤ deficit h}

def localMap (a : Fin 15 → ℝ) (r : ℝ) (h : Fin 15 → ℝ) : Fin 2 → ℝ :=
  project ((localBound a r)⁻¹ • h)

def localProjection (a : Fin 15 → ℝ) (r : ℝ) : Set (Fin 2 → ℝ) :=
  localMap a r '' localCore a r

theorem localBound_pos (a : Fin 15 → ℝ) (r : ℝ) : 0 < localBound a r :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem local_total_le {a h : Fin 15 → ℝ} {r : ℝ} (hh : h ∈ cube a r) :
    total h ≤ localBound a r := by
  have hcoord := hh.2 (coordinate15Equiv ⟨Finset.univ, Finset.univ_nonempty⟩)
  have ht : total h ≤ total a + r := by
    simpa [total, entropyCoordinate] using hcoord
  exact ht.trans (le_max_right _ _)

theorem local_normalized_mem {a h : Fin 15 → ℝ} {r : ℝ}
    (hh : h ∈ localCore a r) :
    (localBound a r)⁻¹ • h ∈ AlmostEntropicCone :=
  almostEntropicCone_smul hh.1.1 (inv_nonneg.mpr (localBound_pos a r).le)

theorem local_normalized_total {a h : Fin 15 → ℝ} {r : ℝ}
    (hh : h ∈ localCore a r) : total ((localBound a r)⁻¹ • h) ≤ 1 := by
  rw [map_smul, smul_eq_mul, ← div_eq_inv_mul]
  exact (div_le_one (localBound_pos a r)).mpr (local_total_le hh.1.2)

theorem isCompact_localCore (a : Fin 15 → ℝ) (r : ℝ) :
    IsCompact (localCore a r) :=
  ((isCompact_cube a r).inter_left isClosed_almostEntropicCone).inter_right
    (isClosed_le continuous_const deficit.continuous)

theorem continuous_localMap (a : Fin 15 → ℝ) (r : ℝ) :
    Continuous (localMap a r) := continuous_project.comp (by fun_prop)

theorem isCompact_localProjection (a : Fin 15 → ℝ) (r : ℝ) :
    IsCompact (localProjection a r) :=
  (isCompact_localCore a r).image (continuous_localMap a r)

theorem local_box_bounds {a : Fin 15 → ℝ} {r : ℝ} {z : Fin 2 → ℝ}
    (hz : z ∈ localProjection a r) :
    0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ 1 := by
  obtain ⟨h, hh, rfl⟩ := hz
  have hc := local_normalized_mem hh
  have ht := local_normalized_total hh
  have he := error_nonneg hc
  have he4 := error_le_total hc
  have hd := (deficit_le_principal hc).trans (principal_bounds hc).2
  have hd0 : 0 ≤ deficit ((localBound a r)⁻¹ • h) := by
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (localBound_pos a r).le) hh.2
  simp only [localMap, project, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by positivity, by linarith, hd0, hd.trans ht⟩

theorem local_logarithmic {a : Fin 15 → ℝ} {r : ℝ} {z : Fin 2 → ℝ}
    (hz : z ∈ localProjection a r) (hx : 0 < z 0) :
    z 1 ≤ 10*z 0*Real.log ((Real.exp 1+1)/z 0) := by
  obtain ⟨h, hh, rfl⟩ := hz
  exact logarithmic_of_total_le_one (local_normalized_mem hh)
    (local_normalized_total hh) hx

theorem local_power_upper (a : Fin 15 → ℝ) (r : ℝ) (n : ℕ) :
    ∃ K δ : ℝ, 0 < δ ∧ ∀ z ∈ localProjection a r,
      0 < z 0 → z 0 < δ → z 0 ≤ z 1 → z 1 ≤ 1 →
        z 1^(n+2) ≤ K*z 0^(n+1) := by
  refine ⟨10^(n+2)*(Nat.factorial (n+2) : ℝ)*(Real.exp 1+1), 1, by norm_num, ?_⟩
  intro z hz hx _ _ _
  exact logarithmic_power_bound n hx (local_box_bounds hz).2.1
    (local_box_bounds hz).2.2.1 (local_logarithmic hz hx)

theorem local_steep {a : Fin 15 → ℝ} (ha : a ∈ AlmostEntropicCone)
    (he : error a = 0) (hd : deficit a = 0) {r : ℝ} (hr : 0 < r) :
    ∀ L δ : ℝ, 0 < δ → ∃ z ∈ localProjection a r,
      0 < z 0 ∧ z 0 < δ ∧ z 0 ≤ z 1 ∧ z 1 ≤ 1 ∧ L*z 0 < z 1 := by
  intro L δ hδ
  let R : ℝ := max 1 (max L (1/δ))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRL : L ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRδ : 1/δ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hR : 0 < R := by linarith
  obtain ⟨z, hz, hx, _, _, _, hratio⟩ := steep_projection R 1 zero_lt_one
  obtain ⟨g, hg, rfl⟩ := hz
  let h := a + (r/2) • g
  have hhC : h ∈ AlmostEntropicCone :=
    almostEntropicCone_add ha (almostEntropicCone_smul hg.1 (by positivity))
  have hhQ : h ∈ cube a r := by
    constructor <;> intro i
    all_goals
      have hb := coordinate_bounds hg.1 i
      rw [hg.2.1] at hb
      change _ ≤ _
      simp only [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
  have hhD : 0 ≤ deficit h := by
    simp only [h, map_add, map_smul, smul_eq_mul, hd, zero_add]
    exact mul_nonneg (by positivity) hg.2.2
  have hh : h ∈ localCore a r := ⟨⟨hhC, hhQ⟩, hhD⟩
  let c := (localBound a r)⁻¹ * (r/2)
  have hc : 0 < c := mul_pos (inv_pos.mpr (localBound_pos a r)) (by positivity)
  have hmap : localMap a r h = c • project g := by
    ext i
    fin_cases i <;>
      simp [localMap, project, h, c, map_add, map_smul, he, hd, div_eq_mul_inv] <;> ring
  have hz : c • project g ∈ localProjection a r := ⟨h, hh, hmap⟩
  have hx' : 0 < (c • project g) 0 := mul_pos hc hx
  have hy := (local_box_bounds hz).2.2.2
  have hratio' : R * (c • project g) 0 < (c • project g) 1 := by
    simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm] using
      mul_lt_mul_of_pos_left hratio hc
  refine ⟨c • project g, hz, hx', ?_, ?_, hy, ?_⟩
  · have hRd : 1 ≤ R*δ := (div_le_iff₀ hδ).mp hRδ
    by_contra hn
    have hdx := le_of_not_gt hn
    have hm := mul_le_mul_of_nonneg_left hdx hR.le
    linarith
  · have hm := mul_le_mul_of_nonneg_right hR1 hx'.le
    linarith
  · have hm := mul_le_mul_of_nonneg_right hRL hx'.le
    linarith

theorem semialgebraic_localProjection {a : Fin 15 → ℝ} {r : ℝ}
    {O : Set (Fin 15 → ℝ)} (hQ : cube a r ⊆ O)
    (hs : Entropy.IsSemialgebraic (AlmostEntropicCone ∩ O)) :
    Entropy.IsSemialgebraic (localProjection a r) := by
  have hcore : Entropy.IsSemialgebraic (localCore a r) := by
    have h := (hs.inter (semialgebraic_cube a r)).inter
      (semialgebraic_linear_nonneg deficit.toLinearMap)
    convert h using 1
    ext x
    have hQx : x ∈ cube a r → x ∈ O := fun hx => hQ hx
    simp only [localCore, mem_inter_iff, mem_setOf_eq]
    tauto
  let L : (Fin 15 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    LinearMap.pi (fun i => if i = 0 then
      ((localBound a r)⁻¹/4) • error.toLinearMap
      else (localBound a r)⁻¹ • deficit.toLinearMap)
  have hL : (L : (Fin 15 → ℝ) → (Fin 2 → ℝ)) = localMap a r := by
    ext h i
    fin_cases i <;> simp [L, localMap, project, div_eq_mul_inv] <;> ring
  simpa only [hL, localProjection] using semialgebraic_linear_image hcore L

/-- The literal local manuscript statement, with arbitrary ambient open O. -/
theorem local_not_semialgebraic {a : Fin 15 → ℝ} (ha : a ∈ AlmostEntropicCone)
    (he : error a = 0) (hd : deficit a = 0) {O : Set (Fin 15 → ℝ)}
    (hO : IsOpen O) (haO : a ∈ O) :
    ¬ Entropy.IsSemialgebraic (AlmostEntropicCone ∩ O) := by
  obtain ⟨r, hr, hQ⟩ := exists_cube_subset hO haO
  intro hs
  exact not_semialgebraic_of_compact_near_linear (isCompact_localProjection a r)
    (fun _ hz => (local_box_bounds hz).2.2.2) (local_power_upper a r)
    (local_steep ha he hd hr) (semialgebraic_localProjection hQ hs)

end DiscreteEntropy.GMMCone
