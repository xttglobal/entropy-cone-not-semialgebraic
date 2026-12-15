/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.NearLinearObstruction
import Mathlib.Algebra.MvPolynomial.Degrees

/-! Quantitative coefficient separation for the entropy approximation rate.
These lemmas do not assert the final format-versus-accuracy endpoint. -/
noncomputable section
open scoped BigOperators
open MvPolynomial
namespace DiscreteEntropy.Approximation

/-- At most N coefficients, one equal to one, leave an empty band among
N disjoint bands below one. No arithmetic restriction on coefficients. -/
theorem exists_empty_coefficient_band {α : Type*} [DecidableEq α]
    (s : Finset α) (c : α → ℝ) (N : ℕ) (hcard : s.card ≤ N)
    (q₀ : α) (hq₀ : q₀ ∈ s) (hc₀ : c q₀ = 1)
    (b : ℕ → ℝ) (hb : Antitone b) (hb₀ : b 0 = 1) :
    ∃ j < N, ∀ q ∈ s, c q < b j → c q < b (j+1) := by
  classical
  by_contra h
  push Not at h
  have hw (j : Fin N) : ∃ q : {q // q ∈ s.erase q₀},
      b (j.val+1) ≤ c q.val ∧ c q.val < b j.val := by
    obtain ⟨q,hq,hhi,hlo⟩ := h j.val j.isLt
    have hne : q ≠ q₀ := by
      intro he
      have hj := hb (Nat.zero_le j.val)
      rw [he,hc₀] at hhi
      rw [hb₀] at hj
      linarith
    exact ⟨⟨q,Finset.mem_erase.mpr ⟨hne,hq⟩⟩,hlo,hhi⟩
  choose f hf using hw
  have hinj : Function.Injective f := by
    intro i j he
    have hv : c (f i).val = c (f j).val := congrArg (fun q => c q.val) he
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · have hbij := hb (show i.val+1 ≤ j.val by omega)
      have hi := (hf i).1
      have hj := (hf j).2
      linarith
    · exact hij
    · have hbji := hb (show j.val+1 ≤ i.val by omega)
      have hi := (hf i).2
      have hj := (hf j).1
      linarith
  have hc : N ≤ (s.erase q₀).card := by
    simpa using Fintype.card_le_of_injective f hinj
  have hlt := Finset.card_erase_lt_of_mem hq₀
  omega

/-- The leading monomial controls evaluation up to an explicit residual.
Unlike the root obstruction, this does not assume the evaluation is zero. -/
theorem leading_evaluation_lower
    (s : Finset (Fin 2 →₀ ℕ)) (c : (Fin 2 →₀ ℕ) → ℝ)
    (m : Fin 2 →₀ ℕ) (hm : m ∈ s)
    (hmin : ∀ q ∈ s, m 0+m 1 ≤ q 0+q 1 ∧
      (q ≠ m → m 0 < q 0 ∨ m 0+m 1 < q 0+q 1))
    (x y K : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1)
    (hpower : y^(m 0+2) ≤ K*x^(m 0+1)) :
    (|c m|-(∑ q ∈ s.erase m, |c q|)*(1+K)*x/y)*(x^m 0*y^m 1) ≤
      |∑ q ∈ s, c q*(x^q 0*y^q 1)| := by
  have hy0 : 0 < y := hx.trans_le hxy
  let L := x^m 0*y^m 1
  let W := x^m 0*y
  let S : ℝ := ∑ q ∈ s.erase m, |c q|
  have hW : 0 < W := mul_pos (pow_pos hx _) hy0
  have hL : 0 < L := mul_pos (pow_pos hx _) (pow_pos hy0 _)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun q _ => abs_nonneg _)
  have hmon (q : Fin 2 →₀ ℕ) : 0 ≤ x^q 0*y^q 1 :=
    mul_nonneg (pow_nonneg hx.le _) (pow_nonneg hy0.le _)
  have hweight :
      (∑ q ∈ s.erase m, |c q| * (x^q 0*y^q 1))*W ≤ S*L*(1+K)*x^(m 0+1) := by
    calc
      _ = ∑ q ∈ s.erase m, |c q| * ((x^q 0*y^q 1)*W) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro q _
        ring
      _ ≤ ∑ q ∈ s.erase m, |c q| * (L*(x^(m 0+1)+y^(m 0+2))) := by
        apply Finset.sum_le_sum
        intro q hq
        have hqs := Finset.mem_of_mem_erase hq
        exact mul_le_mul_of_nonneg_left
          (weighted_plane_monomial_le hx hxy hy (q 0) (q 1) (m 0) (m 1)
            (hmin q hqs).1 ((hmin q hqs).2 (Finset.mem_erase.mp hq).1))
          (abs_nonneg _)
      _ = S*L*(x^(m 0+1)+y^(m 0+2)) := by rw [← Finset.sum_mul]; ring
      _ ≤ S*L*((1+K)*x^(m 0+1)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hS hL.le)
        nlinarith only [hpower]
      _ = _ := by ring
  have hcancel :
      ∑ q ∈ s.erase m, |c q| * (x^q 0*y^q 1) ≤ S*(1+K)*x/y*L := by
    apply (mul_le_mul_iff_right₀ hW).mp
    calc
      _ = (∑ q ∈ s.erase m, |c q| * (x^q 0*y^q 1))*W := mul_comm _ _
      _ ≤ S*L*(1+K)*x^(m 0+1) := hweight
      _ = W*(S*(1+K)*x/y*L) := by
        dsimp [W]
        rw [pow_succ]
        field_simp
  have htri : |∑ q ∈ s.erase m, c q*(x^q 0*y^q 1)| ≤
      ∑ q ∈ s.erase m, |c q| * (x^q 0*y^q 1) := by
    calc
      _ ≤ ∑ q ∈ s.erase m, |c q*(x^q 0*y^q 1)| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro q _
        rw [abs_mul,abs_of_nonneg (hmon q)]
  have hreverse : |c m| * L ≤ |∑ q ∈ s, c q*(x^q 0*y^q 1)|+
      |∑ q ∈ s.erase m, c q*(x^q 0*y^q 1)| := by
    have he : c m*L = (∑ q ∈ s, c q*(x^q 0*y^q 1))-
        (∑ q ∈ s.erase m, c q*(x^q 0*y^q 1)) := by
      rw [← Finset.sum_erase_add _ _ hm]
      dsimp [L]
      ring
    calc
      _ = |c m*L| := by rw [abs_mul,abs_of_pos hL]
      _ = _ := congrArg abs he
      _ ≤ _ := abs_sub _ _
  change (|c m|-S*(1+K)*x/y)*L ≤ _
  nlinarith only [hreverse,htri,hcancel]

end DiscreteEntropy.Approximation
