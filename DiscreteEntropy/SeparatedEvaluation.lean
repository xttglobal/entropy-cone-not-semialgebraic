/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.PolynomialCoefficientBounds

/-! A coefficient-independent evaluation bound from strongly separated rows.
This is a finite interpolation lemma, not the entropy rate endpoint. -/
noncomputable section
open scoped BigOperators
namespace DiscreteEntropy.Approximation.Separated

/-- A small signed sum with a large term has two distinct near-maximal terms. -/
theorem two_large_terms (N : ℕ) (hN : 0 < N) (t : Fin N → ℝ)
    (a : ℝ) (ha : 0 < a) (hlarge : ∃ k, a ≤ |t k|)
    (hsmall : |∑ k, t k| < a/2) :
    ∃ i j : Fin N, i < j ∧ 0 < |t i| ∧ 0 < |t j| ∧
      (∀ k, |t k| < (2*(N : ℝ))* |t i|) ∧
      (∀ k, |t k| < (2*(N : ℝ))* |t j|) := by
  classical
  letI : NeZero N := ⟨by omega⟩
  obtain ⟨i,_,hmax⟩ := Finset.univ.exists_max_image (fun k => |t k|)
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin N)).Nonempty)
  have hm (k) : |t k| ≤ |t i| := hmax k (Finset.mem_univ _)
  obtain ⟨k,hk⟩ := hlarge
  have hai : a ≤ |t i| := hk.trans (hm k)
  have hi : 0 < |t i| := ha.trans_le hai
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 < 2*(N : ℝ) := by positivity
  have hother : ∃ j, j ≠ i ∧ |t i| < (2*(N : ℝ))* |t j| := by
    by_contra hn
    push Not at hn
    have hsum : ∑ j ∈ Finset.univ.erase i, |t j| ≤ |t i|/2 := by
      calc
        _ ≤ ∑ _j ∈ Finset.univ.erase i, |t i|/(2*(N : ℝ)) := by
          apply Finset.sum_le_sum
          intro j hj
          exact (le_div_iff₀ hL).mpr (by simpa only [mul_comm] using hn j (Finset.mem_erase.mp hj).1)
        _ = ((Finset.univ.erase i).card : ℝ)*(|t i|/(2*(N : ℝ))) := by simp
        _ ≤ (N : ℝ)*(|t i|/(2*(N : ℝ))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (show (Finset.univ.erase i).card ≤ N by
            simpa using Finset.card_le_card (Finset.erase_subset i Finset.univ))
        _ = |t i|/2 := by field_simp
    have hid : t i = (∑ j, t j)-(∑ j ∈ Finset.univ.erase i, t j) := by
      have hh := Finset.sum_erase_add Finset.univ t (Finset.mem_univ i)
      linarith only [hh]
    have htri : |t i| ≤ |∑ j, t j| + ∑ j ∈ Finset.univ.erase i, |t j| := by
      calc
        _ = |(∑ j, t j)-(∑ j ∈ Finset.univ.erase i, t j)| := congrArg abs hid
        _ ≤ |∑ j, t j| + |∑ j ∈ Finset.univ.erase i, t j| := abs_sub _ _
        _ ≤ _ := add_le_add le_rfl (Finset.abs_sum_le_sum_abs t (Finset.univ.erase i))
    linarith
  obtain ⟨j,hji,hj⟩ := hother
  have hjpos : 0 < |t j| := by nlinarith only [hi,hj]
  have himax (k) : |t k| < (2*(N : ℝ))* |t i| := by
    have hh := mul_le_mul_of_nonneg_right hNR hi.le
    linarith only [hm k,hi,hh]
  have hjmax (k) : |t k| < (2*(N : ℝ))* |t j| := (hm k).trans_lt hj
  rcases lt_or_gt_of_ne hji with h | h
  · exact ⟨j,i,h,hjpos,hi,hjmax,himax⟩
  · exact ⟨i,j,h,hi,hjpos,himax,hjmax⟩

/-- N positive evaluation rows whose ordered cross ratios separate by (2N)^2
detect every coefficient vector with one coefficient of absolute value one.
No arithmetic or lower bound on its other coefficients is required. -/
theorem matrix_value_lower (N : ℕ) (hN : 0 < N)
    (M : Fin N → Fin N → ℝ) (a : ℝ) (ha : 0 < a)
    (hM : ∀ r i, a ≤ M r i)
    (hsep : ∀ r s, r < s → ∀ i j, i < j →
      (2*(N : ℝ))^2*M r i*M s j ≤ M r j*M s i)
    (c : Fin N → ℝ) (hc : ∃ i, |c i| = 1) :
    ∃ r, a/2 ≤ |∑ i, c i*M r i| := by
  classical
  letI : NeZero N := ⟨by omega⟩
  let t (r i : Fin N) := c i*M r i
  have hpos (r i) : 0 < M r i := ha.trans_le (hM r i)
  have habs (r i) : |t r i| = |c i| * M r i := by
    dsimp only [t]
    rw [abs_mul,abs_of_pos (hpos r i)]
  by_contra hn
  push Not at hn
  have hpairs (r : Fin N) :
      ∃ i j : Fin N, i < j ∧ 0 < |t r i| ∧ 0 < |t r j| ∧
        (∀ k, |t r k| < (2*(N : ℝ))* |t r i|) ∧
        (∀ k, |t r k| < (2*(N : ℝ))* |t r j|) := by
    apply two_large_terms N hN (t r) a ha _ (hn r)
    obtain ⟨i,hi⟩ := hc
    refine ⟨i,?_⟩
    rw [habs,hi,one_mul]
    exact hM r i
  choose f g hfg hfpos hgpos hf hg using hpairs
  have hL : 0 < 2*(N : ℝ) := by positivity
  have horder (r s : Fin N) (hrs : r < s) : f s < f r := by
    have hnot : ¬ f r < g s := by
      intro hij
      have hcross : (2*(N : ℝ))^2* |t r (f r)| * |t s (g s)| ≤
          |t r (g s)| * |t s (f r)| := by
        simp only [habs]
        have hh := mul_le_mul_of_nonneg_left (hsep r s hrs (f r) (g s) hij)
          (mul_nonneg (abs_nonneg (c (f r))) (abs_nonneg (c (g s))))
        nlinarith only [hh]
      have hreverse : |t r (g s)| * |t s (f r)| <
          (2*(N : ℝ))^2* |t r (f r)| * |t s (g s)| := by
        calc
          _ ≤ |t r (g s)| * ((2*(N : ℝ))* |t s (g s)|) :=
            mul_le_mul_of_nonneg_left (hg s (f r)).le (abs_nonneg _)
          _ = ((2*(N : ℝ))* |t s (g s)|)* |t r (g s)| := by ring
          _ < ((2*(N : ℝ))* |t s (g s)|)*((2*(N : ℝ))* |t r (f r)|) :=
            mul_lt_mul_of_pos_left (hf r (g s)) (mul_pos hL (hgpos s))
          _ = _ := by ring
      exact (not_lt_of_ge hcross) hreverse
    exact (hfg s).trans_le (le_of_not_gt hnot)
  have hinj : Function.Injective f := by
    intro r s he
    rcases lt_trichotomy r s with h | h | h
    · have hh := horder r s h
      rw [he] at hh
      exact False.elim ((lt_irrefl _) hh)
    · exact h
    · have hh := horder s r h
      rw [he] at hh
      exact False.elim ((lt_irrefl _) hh)
  have hsurj : Function.Surjective f := Finite.surjective_of_injective hinj
  obtain ⟨r,hr⟩ := hsurj (⟨N-1,by omega⟩ : Fin N)
  have hlast := hfg r
  rw [hr] at hlast
  have hval := (g r).isLt
  have hlastval : N-1 < (g r).val := hlast
  omega

end DiscreteEntropy.Approximation.Separated
