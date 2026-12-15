/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.GMMConeUpper
import DiscreteEntropy.LogarithmicPowerBound
import Entropy.SemialgebraicProjectionProof

/-! The full actual almost-entropic cone, normalized by joint entropy and
projected to the four-CMI error and Ingleton deficit. No face is imposed. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace DiscreteEntropy.GMMCone

def normalized : Set (Fin 15 → ℝ) :=
  {h | h ∈ AlmostEntropicCone ∧ total h = 1 ∧ 0 ≤ deficit h}

def project (h : Fin 15 → ℝ) : Fin 2 → ℝ := ![error h / 4, deficit h]

def projection : Set (Fin 2 → ℝ) := project '' normalized

theorem continuous_project : Continuous project := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [project] <;> fun_prop

theorem isClosed_normalized : IsClosed normalized :=
  isClosed_almostEntropicCone.inter
    ((isClosed_eq total.continuous continuous_const).inter
      (isClosed_le continuous_const deficit.continuous))

theorem isCompact_normalized : IsCompact normalized := by
  apply (isCompact_Icc : IsCompact (Icc (fun _ : Fin 15 => (0 : ℝ))
    (fun _ : Fin 15 => (1 : ℝ)))).of_isClosed_subset isClosed_normalized
  intro h hh
  have hb (s : Coordinate) : 0 ≤ entropyCoordinate s h ∧ entropyCoordinate s h ≤ 1 := by
    simpa only [hh.2.1] using entropy_bounds hh.1 s
  constructor <;> intro i
  · have he : (⟨(coordinate15Equiv.symm i).val,
        (coordinate15Equiv.symm i).property⟩ : NonemptyCoordinate) = coordinate15Equiv.symm i := rfl
    simpa only [entropyCoordinate_apply, decode15, extend15, dif_pos
      (coordinate15Equiv.symm i).property, he, Equiv.apply_symm_apply] using
      (hb (coordinate15Equiv.symm i).val).1
  · have he : (⟨(coordinate15Equiv.symm i).val,
        (coordinate15Equiv.symm i).property⟩ : NonemptyCoordinate) = coordinate15Equiv.symm i := rfl
    simpa only [entropyCoordinate_apply, decode15, extend15, dif_pos
      (coordinate15Equiv.symm i).property, he, Equiv.apply_symm_apply] using
      (hb (coordinate15Equiv.symm i).val).2

theorem isCompact_projection : IsCompact projection :=
  isCompact_normalized.image continuous_project

theorem box_bounds {z : Fin 2 → ℝ} (hz : z ∈ projection) :
    0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ 1 := by
  obtain ⟨h, hh, rfl⟩ := hz
  have he := error_nonneg hh.1
  have he' := error_le_total hh.1
  have hd := (deficit_le_principal hh.1).trans (principal_bounds hh.1).2
  rw [hh.2.1] at he' hd
  simp only [project, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by positivity, by linarith, hh.2.2, hd⟩

private def linearPolynomial (L : (Fin 15 → ℝ) →L[ℝ] ℝ) :
    MvPolynomial (Fin 15) ℝ := ∑ i, MvPolynomial.C (coefficients L i) * MvPolynomial.X i

private theorem eval_linearPolynomial (L : (Fin 15 → ℝ) →L[ℝ] ℝ) (h : Fin 15 → ℝ) :
    MvPolynomial.eval h (linearPolynomial L) = L h := by
  simpa [linearPolynomial, dotProduct] using coefficients_dot L h

private theorem semialgebraic_level (L : (Fin 15 → ℝ) →L[ℝ] ℝ) (c : ℝ) :
    Entropy.IsSemialgebraic {h | L h = c} := by
  convert Entropy.IsSemialgebraic.zero (linearPolynomial L - MvPolynomial.C c) using 1
  ext h
  change (L h = c) ↔ MvPolynomial.eval h (linearPolynomial L - MvPolynomial.C c) = 0
  rw [map_sub, eval_linearPolynomial, MvPolynomial.eval_C, sub_eq_zero]

private theorem semialgebraic_nonneg (L : (Fin 15 → ℝ) →L[ℝ] ℝ) :
    Entropy.IsSemialgebraic {h | 0 ≤ L h} := by
  convert (Entropy.IsSemialgebraic.positive (-linearPolynomial L)).compl using 1
  ext h
  simp [eval_linearPolynomial]

theorem semialgebraic_projection (hs : Entropy.IsSemialgebraic AlmostEntropicCone) :
    Entropy.IsSemialgebraic projection := by
  have hb : Entropy.IsSemialgebraic normalized :=
    hs.inter ((semialgebraic_level total 1).inter (semialgebraic_nonneg deficit))
  have hp := hb.polynomial_image
    ![linearPolynomial ((1/4 : ℝ) • error), linearPolynomial deficit]
  have he : (fun h : Fin 15 → ℝ => fun i => MvPolynomial.eval h
      (![linearPolynomial ((1/4 : ℝ) • error), linearPolynomial deficit] i)) = project := by
    funext h i
    fin_cases i <;> simp [project, eval_linearPolynomial, div_eq_mul_inv, mul_comm]
  simpa only [he, projection] using hp

theorem logarithmic_projection {z : Fin 2 → ℝ} (hz : z ∈ projection) (hx : 0 < z 0) :
    z 1 ≤ 10*z 0*Real.log ((Real.exp 1+1)/z 0) := by
  obtain ⟨h, hh, rfl⟩ := hz
  change 0 < error h / 4 at hx
  have he : 0 < error h := by linarith
  have hM := (principal_bounds hh.1).2
  rw [hh.2.1] at hM
  have hupper := logarithmic_upper hh.1
  have hlog : Real.log (Real.exp 1+principal h/error h) ≤
      Real.log (Real.exp 1+1/error h) := by
    apply Real.log_le_log
    · have hm0 := (principal_bounds hh.1).1
      positivity
    · linarith only [div_le_div_of_nonneg_right hM he.le]
  have hlog' : Real.log (Real.exp 1+1/error h) ≤
      Real.log ((Real.exp 1+1)/(error h/4)) := by
    apply Real.log_le_log (by positivity)
    apply (le_div_iff₀ hx).mpr
    have he4 := error_le_total hh.1
    rw [hh.2.1] at he4
    have hprod := mul_le_mul_of_nonneg_left he4 (Real.exp_pos 1).le
    field_simp
    nlinarith [Real.exp_pos 1]
  have hscale := mul_le_mul_of_nonneg_left (hlog.trans hlog')
    (show 0 ≤ 5*error h by positivity)
  simp only [project, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

theorem power_upper (n : ℕ) : ∃ K δ : ℝ, 0 < δ ∧
    ∀ z ∈ projection, 0 < z 0 → z 0 < δ → z 0 ≤ z 1 → z 1 ≤ 1 →
      z 1^(n+2) ≤ K*z 0^(n+1) := by
  refine ⟨10^(n+2)*(Nat.factorial (n+2) : ℝ)*(Real.exp 1+1), 1, by norm_num, ?_⟩
  intro z hz hx _ _ _
  exact logarithmic_power_bound n hx (box_bounds hz).2.1 (box_bounds hz).2.2.1
    (logarithmic_projection hz hx)

end DiscreteEntropy.GMMCone
