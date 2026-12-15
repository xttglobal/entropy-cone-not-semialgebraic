/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.EntropyLocalizedEvaluation
import DiscreteEntropy.EntropyEffectiveRate

/-! The localized-sphere format error floor that keeps the input-polynomial count and degree separate.
The approximant may be nonconvex and use any finite Boolean combination. -/
noncomputable section
open scoped BigOperators
open MvPolynomial Metric Set
namespace DiscreteEntropy.Approximation

namespace FactorialRate

def accuracy (s D : ℕ) : ℝ := margin s D/(128*(Rate.lip D : ℝ))

theorem accuracy_pos (s D : ℕ) (hD : 1 ≤ D) : 0 < accuracy s D := by
  have hl : (0 : ℝ) < Rate.lip D := by exact_mod_cast Rate.lip_pos D hD
  exact div_pos (margin_pos s D) (mul_pos (by norm_num) hl)

theorem accuracy_small (s D : ℕ) (hD : 1 ≤ D) : 6*accuracy s D < 1 := by
  have hl : (1 : ℝ) ≤ Rate.lip D := by exact_mod_cast Rate.lip_pos D hD
  have hp : (0 : ℝ) < 128*(Rate.lip D : ℝ) := by positivity
  rw [accuracy,← mul_div_assoc]
  apply (div_lt_iff₀ hp).mpr
  have hm := margin_le_one s D
  nlinarith only [hl,hm]

theorem accuracy_identity (s D : ℕ) (hD : 1 ≤ D) :
    (Rate.lip D : ℝ)*(6*accuracy s D) = (3/64 : ℝ)*margin s D := by
  have hl : (Rate.lip D : ℝ) ≠ 0 := by exact_mod_cast (Rate.lip_pos D hD).ne'
  rw [accuracy]
  field_simp
  ring

end FactorialRate

theorem localized_atom_frontier_family_gap {I : Type*} [Fintype I]
    (s D : ℕ) (hD : 1 ≤ D) (hcard : Fintype.card I ≤ s)
    (E : Set Plane) (hE : IsCompact E) (he : E.Nonempty)
    (P : I → MvPolynomial (Fin 2) ℝ) (hP : ∀ i, P i ≠ 0)
    (hPD : ∀ i, (P i).totalDegree ≤ D)
    (hcover : ∀ w ∈ frontier E, ∃ i, eval w (P i) = 0) :
    FactorialRate.accuracy s D ≤ hausdorffDist E GMMCone.projection := by
  classical
  by_contra hn
  have hn' := lt_of_not_ge hn
  choose Q hQP hcoeff hmax hzero using
    (fun i => exists_coefficient_normalization (P i) (hP i))
  have hQD (i) := (hQP i).trans (hPD i)
  obtain ⟨z,hz,hfront,_,hvalue⟩ := localized_family_polynomial_frontier_value s D hcard Q hQD hmax
  have hclose := close_of_hausdorff_lt hE GMMCone.isCompact_projection he projection_nonempty hn'
  obtain ⟨w,hw,hdist⟩ := frontier_near_of_close GMMCone.isCompact_projection.isClosed
    GMMCone.convex_projection hE.isClosed (FactorialRate.accuracy_pos s D hD) hclose hfront
  obtain ⟨i,hi⟩ := hcover w hw
  have hzabs : ∀ j, |z j| ≤ 1 := by
    have hb := GMMCone.box_bounds hz
    intro j
    fin_cases j
    · change |z 0| ≤ 1
      rw [abs_of_nonneg hb.1]
      exact hb.2.1
    · change |z 1| ≤ 1
      rw [abs_of_nonneg hb.2.2.1]
      exact hb.2.2.2
  have hwabs : ∀ j, |w j| ≤ 2 := by
    intro j
    have hc : |w j-z j| ≤ dist w z := by simpa only [Real.dist_eq] using dist_le_pi_dist w z j
    have hh := abs_sub_abs_le_abs_sub (w j) (z j)
    have hj := hzabs j
    have hsmall := FactorialRate.accuracy_small s D hD
    linarith only [hc,hh,hj,hdist,hsmall]
  have hwzero : eval w (Q i) = 0 := hzero i w hi
  have hLip := normalized_polynomial_lipschitz (Q i) D (hQD i) (hcoeff i) z w
    (fun j => (hzabs j).trans (by norm_num)) hwabs
  rw [hwzero,sub_zero] at hLip
  have hLip' : |eval z (Q i)| ≤ (Rate.lip D : ℝ)*dist z w := by
    simpa only [Rate.lip,Rate.count,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hLip
  have hLpos : (0 : ℝ) < Rate.lip D := by exact_mod_cast Rate.lip_pos D hD
  have hnear := mul_lt_mul_of_pos_left (show dist z w < 6*FactorialRate.accuracy s D by
    simpa only [dist_comm] using hdist) hLpos
  have hid := FactorialRate.accuracy_identity s D hD
  have ht := FactorialRate.margin_pos s D
  have hv := hvalue i
  nlinarith only [hv,hLip',hnear,hid,ht]

theorem localized_atom_format_entropy_gap (s d : ℕ) (E : Set Plane)
    (hE : IsCompact E) (he : E.Nonempty) (hf : HasFormat s d E) :
    FactorialRate.accuracy s (max 1 d) ≤ hausdorffDist E GMMCone.projection := by
  classical
  obtain ⟨f,hf,hcard,hdeg⟩ := hf
  let F := f.atoms.filter (fun P => P ≠ 0)
  let I := {P // P ∈ F}
  have hcount : Fintype.card I ≤ s := by
    simpa only [I,Fintype.card_coe] using (Finset.card_filter_le _ _).trans hcard
  apply localized_atom_frontier_family_gap s (max 1 d) (le_max_left _ _) hcount E hE he
    (fun i : I => i.val)
  · intro i
    exact (Finset.mem_filter.mp i.property).2
  · intro i
    exact (hdeg i.val (Finset.mem_filter.mp i.property).1).trans (le_max_right _ _)
  · intro w hw
    obtain ⟨P,hPa,hPn,hval⟩ := f.frontier_atom (by simpa only [hf] using hw)
    exact ⟨⟨P,Finset.mem_filter.mpr ⟨hPa,hPn⟩⟩,hval⟩

end DiscreteEntropy.Approximation
