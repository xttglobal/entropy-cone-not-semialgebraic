/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.SeparatedManyRows

/-! Finite-scale dominance of one monomial. This is an algebraic ingredient
for a quantitative corner obstruction, not an entropy approximation endpoint. -/
noncomputable section
open scoped BigOperators
namespace DiscreteEntropy.Approximation.Corner

theorem close_rows_unique (L a b : ℝ) (hL : 0 < L) (u v r s : ℕ)
    (huv : u ≠ v)
    (hr : |(a-(3*(r : ℝ)+1)*L*u)-(b-(3*(r : ℝ)+1)*L*v)| ≤ L)
    (hs : |(a-(3*(s : ℝ)+1)*L*u)-(b-(3*(s : ℝ)+1)*L*v)| ≤ L) : r=s := by
  have hr' := abs_le.mp hr
  have hs' := abs_le.mp hs
  have hdiff : |(3*((r : ℝ)-s)*L)*((u : ℝ)-v)| ≤ 2*L := by
    rw [abs_le]
    constructor <;> nlinarith only [hr'.1,hr'.2,hs'.1,hs'.2]
  by_contra hne
  have hru : (1 : ℝ) ≤ |(r : ℝ)-s| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hh : (r : ℝ)+1 ≤ s := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith : (r : ℝ)-s ≤ 0)]
      linarith
    · have hh : (s : ℝ)+1 ≤ r := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith : 0 ≤ (r : ℝ)-s)]
      linarith
  have huv' : (1 : ℝ) ≤ |(u : ℝ)-v| := by
    rcases lt_or_gt_of_ne huv with h | h
    · have hh : (u : ℝ)+1 ≤ v := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith : (u : ℝ)-v ≤ 0)]
      linarith
    · have hh : (v : ℝ)+1 ≤ u := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith : 0 ≤ (u : ℝ)-v)]
      linarith
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<3),
    abs_of_pos hL] at hdiff
  have hh := mul_le_mul hru huv' (by norm_num : (0 : ℝ) ≤ 1) (abs_nonneg _)
  nlinarith only [hh,hdiff,hL]

/-- One of N²+1 logarithmic scales separates every two weighted exponents. -/
theorem exists_separated_scale {α : Type*} [Fintype α]
    (a : α → ℝ) (w : α → ℕ) (hw : Function.Injective w)
    (L : ℝ) (hL : 0 < L) :
    ∃ r : Fin (Fintype.card α^2+1), ∀ i j, i ≠ j →
      L < |(a i-(3*(r.val : ℝ)+1)*L*w i)-
        (a j-(3*(r.val : ℝ)+1)*L*w j)| := by
  classical
  let B : α × α → Finset (Fin (Fintype.card α^2+1)) := fun ij =>
    Finset.univ.filter (fun r => ij.1 ≠ ij.2 ∧
      |(a ij.1-(3*(r.val : ℝ)+1)*L*w ij.1)-
        (a ij.2-(3*(r.val : ℝ)+1)*L*w ij.2)| ≤ L)
  have hB (ij : α × α) : (B ij).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro r hr s hs
    have hr' := (Finset.mem_filter.mp hr).2
    have hs' := (Finset.mem_filter.mp hs).2
    apply Fin.ext
    exact close_rows_unique L (a ij.1) (a ij.2) hL (w ij.1) (w ij.2)
      r.val s.val (fun he => hr'.1 (hw he)) hr'.2 hs'.2
  obtain ⟨r,hr⟩ := Separated.exists_row_outside_family
    (Fintype.card α^2+1) 1 B hB (by simp [pow_two])
  refine ⟨r,?_⟩
  intro i j hij
  by_contra h
  exact hr (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij,le_of_not_gt h⟩)

theorem exists_dominant_score {α : Type*} [Fintype α] [Nonempty α]
    (a : α → ℝ) (w : α → ℕ) (hw : Function.Injective w)
    (L : ℝ) (hL : 0 < L) :
    ∃ (r : Fin (Fintype.card α^2+1)) (i : α), ∀ j, j ≠ i →
      a j-(3*(r.val : ℝ)+1)*L*w j+L <
        a i-(3*(r.val : ℝ)+1)*L*w i := by
  classical
  obtain ⟨r,hr⟩ := exists_separated_scale a w hw L hL
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image
    (fun i => a i-(3*(r.val : ℝ)+1)*L*w i) Finset.univ_nonempty
  refine ⟨r,i,?_⟩
  intro j hji
  have hj := hi j (Finset.mem_univ _)
  have hh := hr j i hji
  rw [abs_of_nonpos (sub_nonpos.mpr hj)] at hh
  linarith only [hh]

theorem power_weight_exp {α : Type*} (c : α → ℝ) (w : α → ℕ)
    (hc : ∀ i, c i ≠ 0) (b : ℝ) (i : α) :
    |c i| *(Real.exp (-b))^(w i) =
      Real.exp (Real.log |c i|-b*(w i : ℝ)) := by
  calc
    _ = Real.exp (Real.log |c i|)*Real.exp ((w i : ℝ)*(-b)) := by
      rw [Real.exp_log (abs_pos.mpr (hc i)),Real.exp_nat_mul]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem exists_dominant_power {α : Type*} [Fintype α] [Nonempty α]
    (c : α → ℝ) (w : α → ℕ) (hc : ∀ i, c i ≠ 0)
    (hw : Function.Injective w) :
    ∃ (r : Fin (Fintype.card α^2+1)) (i : α),
      let t := Real.exp (-((3*(r.val : ℝ)+1)*Real.log (4*Fintype.card α)))
      ∀ j, j ≠ i →
        (4*Fintype.card α : ℝ)*(|c j| *t^(w j)) < |c i| *t^(w i) := by
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hn1 : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hL : 0 < Real.log (4*Fintype.card α : ℝ) :=
    Real.log_pos (by linarith only [hn1])
  obtain ⟨r,i,hi⟩ := exists_dominant_score (fun i => Real.log |c i|) w hw _ hL
  refine ⟨r,i,?_⟩
  dsimp only
  intro j hji
  have hh := Real.exp_lt_exp.mpr (hi j hji)
  rw [Real.exp_add,Real.exp_log (by positivity : (0 : ℝ)<4*Fintype.card α)] at hh
  rw [power_weight_exp c w hc _ j,power_weight_exp c w hc _ i]
  simpa only [mul_comm] using hh

end DiscreteEntropy.Approximation.Corner
