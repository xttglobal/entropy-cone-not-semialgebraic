/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.FullBaseGeometry

/-! An explicit cubical net in fifteen coordinates. Its cardinality grows
as q^15; only the logarithm of that count enters the polynomial degree. -/
noncomputable section
open scoped BigOperators Classical
open Set Metric
namespace DiscreteEntropy.Approximation.FullBase

abbrev GridIndex (q : ℕ) := Fin 15 → Fin (6*(15*q)+1)
def gridPoint (q : ℕ) (v : GridIndex q) : Space :=
  fun i => (v i).val/(15*(q : ℝ))-3

theorem grid_card (q : ℕ) : Fintype.card (GridIndex q)=(90*q+1)^15 := by
  simp only [GridIndex,Fintype.card_fun,Fintype.card_fin]
  congr 1
  omega

theorem grid_near (q : ℕ) (hq : 1 ≤ q) (w : Space) (hw : ‖w‖ ≤ 3) :
    ∃ v : GridIndex q, euclid (gridPoint q v-w) ≤ (q : ℝ)⁻¹ := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hb (i : Fin 15) : -3 ≤ w i ∧ w i ≤ 3 := by
    have hh := (norm_le_pi_norm w i).trans hw
    simpa [Real.norm_eq_abs,abs_le] using hh
  have hh (i : Fin 15) := Polygon.interval_grid (15*q) (by omega) (w i) (hb i)
  choose v hv using hh
  refine ⟨v,?_⟩
  let δ : ℝ := (q : ℝ)⁻¹
  have hδ : 0 ≤ δ := le_of_lt (inv_pos.mpr hqR)
  have hc (i : Fin 15) : |(gridPoint q v-w) i| ≤ δ/15 := by
    have he : ((15*q : ℕ) : ℝ)⁻¹=δ/15 := by
      dsimp [δ]
      push_cast
      field_simp
    have hh := hv i
    rw [he] at hh
    simpa only [gridPoint,Pi.sub_apply,Nat.cast_mul,Nat.cast_ofNat] using hh
  have hs : ∑ i : Fin 15, ((gridPoint q v-w) i)^2 ≤ 15*(δ/15)^2 := by
    calc
      _ ≤ ∑ _i : Fin 15, (δ/15)^2 := by
        apply Finset.sum_le_sum
        intro i _
        have h := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ δ/15)).mpr (hc i)
        simpa only [sq_abs] using h
      _ = _ := by simp
  rw [← euclid_sq] at hs
  change euclid (gridPoint q v-w) ≤ δ
  nlinarith only [hs,hδ,euclid_nonneg (gridPoint q v-w),sq_nonneg δ]

theorem grid_coord_bound (q : ℕ) (hq : 1 ≤ q) (v : GridIndex q) (i : Fin 15) :
    |gridPoint q v i| ≤ 3 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hk : ((v i).val : ℝ) ≤ 90*(q : ℝ) := by
    exact_mod_cast (show (v i).val ≤ 90*q by have := (v i).isLt; omega)
  have hn : (0 : ℝ) ≤ (v i).val := Nat.cast_nonneg _
  have hlo := div_nonneg hn (by positivity : (0 : ℝ) ≤ 15*q)
  have hhi : ((v i).val : ℝ)/(15*q) ≤ 6 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  change |((v i).val : ℝ)/(15*q)-3| ≤ 3
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem support_lower (g p x : Space)
    (hg : ∀ i, |g i| ≤ 3) (hp : ‖p‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    -128 ≤ dot (g-p) (x-p) := by
  have hp' (i : Fin 15) : |p i| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm p i).trans hp
  have hx' (i : Fin 15) : |x i| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm x i).trans hx
  have hterm (i : Fin 15) : -8 ≤ (g i-p i)*(x i-p i) := by
    have ha : |g i-p i| ≤ 4 :=
      (abs_sub _ _).trans (by linarith [hg i,hp' i])
    have hb : |x i-p i| ≤ 2 :=
      (abs_sub _ _).trans (by linarith [hx' i,hp' i])
    have hh := mul_le_mul ha hb (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
    rw [← abs_mul] at hh
    simpa only [show -(4*2 : ℝ)= -8 by norm_num] using (abs_le.mp hh).1
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 15))) => hterm i)
  change -128 ≤ ∑ i : Fin 15, (g i-p i)*(x i-p i)
  norm_num only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  linarith only [hh]

end DiscreteEntropy.Approximation.FullBase
