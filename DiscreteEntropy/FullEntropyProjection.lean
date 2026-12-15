/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.EntropyAtomComplexity

/-! Quantitative approximation of the full normalized entropy projection,
including negative Ingleton deficits. The positive boundary witnesses already
used by the polynomial-family theorem remain boundary points of this larger
convex target, so the same count--degree bound holds without a clipping loss. -/
noncomputable section
open Set Metric MvPolynomial
namespace DiscreteEntropy.GMMCone

/-- The entire joint-entropy-one base, with no deficit constraint. -/
def fullNormalized : Set (Fin 15 → ℝ) :=
  {h | h ∈ AlmostEntropicCone ∧ total h = 1}

def fullProjection : Set (Fin 2 → ℝ) := project '' fullNormalized

theorem isCompact_fullNormalized : IsCompact fullNormalized := by
  have hc : IsClosed fullNormalized :=
    isClosed_almostEntropicCone.inter (isClosed_eq total.continuous continuous_const)
  apply (isCompact_Icc : IsCompact (Icc (fun _ : Fin 15 => (0 : ℝ))
    (fun _ : Fin 15 => (1 : ℝ)))).of_isClosed_subset hc
  intro h hh
  have hb (i : Fin 15) : 0 ≤ h i ∧ h i ≤ 1 := by
    have ht := entropy_bounds hh.1 (coordinate15Equiv.symm i).val
    simpa [entropyCoordinate_apply, decode15, extend15,
      (coordinate15Equiv.symm i).property, hh.2] using ht
  exact ⟨fun i => (hb i).1, fun i => (hb i).2⟩

theorem isCompact_fullProjection : IsCompact fullProjection :=
  isCompact_fullNormalized.image continuous_project

theorem convex_fullNormalized : Convex ℝ fullNormalized := by
  intro h hh g hg a b ha hb hab
  refine ⟨convex_almostEntropicCone hh.1 hg.1 ha hb hab, ?_⟩
  simp only [map_add, map_smul, smul_eq_mul, hh.2, hg.2, mul_one]
  exact hab

theorem convex_fullProjection : Convex ℝ fullProjection := by
  intro z hz w hw a b ha hb hab
  obtain ⟨h, hh, rfl⟩ := hz
  obtain ⟨g, hg, rfl⟩ := hw
  refine ⟨a • h+b • g, convex_fullNormalized hh hg ha hb hab, ?_⟩
  ext i
  fin_cases i <;> simp [project, map_add, map_smul, smul_eq_mul] <;> ring

theorem projection_eq_full_inter :
    projection = fullProjection ∩ {z | 0 ≤ z 1} := by
  ext z
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨⟨h, ⟨hh.1, hh.2.1⟩, rfl⟩, hh.2.2⟩
  · rintro ⟨⟨h, hh, rfl⟩, hz⟩
    exact ⟨h, ⟨hh.1, hh.2, hz⟩, rfl⟩

theorem projection_subset_full : projection ⊆ fullProjection := by
  rw [projection_eq_full_inter]
  exact inter_subset_left

theorem fullProjection_nonempty : fullProjection.Nonempty :=
  Approximation.projection_nonempty.mono projection_subset_full

/-- Strictly positive boundary points survive removal of the half-plane cut. -/
theorem positive_frontier_full {z : Fin 2 → ℝ}
    (hz : z ∈ frontier projection) (hp : 0 < z 1) :
    z ∈ frontier fullProjection := by
  have hzs := isCompact_projection.isClosed.frontier_subset hz
  apply (mem_frontier_iff_notMem_interior (projection_subset_full hzs)).mpr
  intro hi
  have ho : IsOpen {w : Fin 2 → ℝ | 0 < w 1} :=
    isOpen_lt continuous_const (continuous_apply 1)
  have hs : {w : Fin 2 → ℝ | 0 < w 1} ⊆ {w : Fin 2 → ℝ | 0 ≤ w 1} := by
    intro w hw
    change 0 ≤ w 1
    exact le_of_lt hw
  have hpos : z ∈ interior {w : Fin 2 → ℝ | 0 ≤ w 1} :=
    interior_maximal hs ho hp
  have his : z ∈ interior projection := by
    rw [projection_eq_full_inter, interior_inter]
    exact ⟨hi, hpos⟩
  exact (mem_frontier_iff_notMem_interior hzs).mp hz his

end DiscreteEntropy.GMMCone
namespace DiscreteEntropy.Approximation

theorem full_family_polynomial_frontier_value {I : Type*} [Fintype I]
    (s D : ℕ) (hcard : Fintype.card I ≤ s) (P : I → MvPolynomial (Fin 2) ℝ)
    (hD : ∀ i, (P i).totalDegree ≤ D)
    (hmax : ∀ i, ∃ q ∈ (P i).support, |(P i).coeff q| = 1) :
    ∃ z ∈ GMMCone.projection, z ∈ frontier GMMCone.fullProjection ∧
      ∀ i, AtomRate.margin s D/2 ≤ |eval z (P i)| := by
  classical
  obtain ⟨z,hz,hsep⟩ := Separated.exists_boundary_chain D
  let B (i : I) := Finset.univ.filter (fun r : Fin (AtomRate.rows s D) =>
    |eval (z r.val) (P i)| < AtomRate.margin s D/2)
  have hB (i : I) : (B i).card ≤ Separated.count D :=
    (AtomRate.polynomial_small_rows_card_lt s D (P i) (hD i) (hmax i) z
      (fun j => (hz j).2.2) hsep).le.trans (support_plane_card (P i) D (hD i))
  have hm : Fintype.card I*Separated.count D < AtomRate.rows s D := by
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hcard) (Separated.count_pos D)
  obtain ⟨r,hr⟩ := Separated.exists_row_outside_family (AtomRate.rows s D)
    (Separated.count D) B hB hm
  have hp : 0 < z r.val 1 :=
    (hz r.val).2.2.2.1.trans_le (hz r.val).2.2.2.2.1
  refine ⟨z r.val, (hz r.val).1,
    GMMCone.positive_frontier_full (hz r.val).2.1 hp, fun i => le_of_not_gt ?_⟩
  intro hi
  exact hr i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)

theorem full_atom_frontier_family_gap {I : Type*} [Fintype I]
    (s D : ℕ) (hD : 1 ≤ D) (hcard : Fintype.card I ≤ s)
    (E : Set Plane) (hE : IsCompact E) (he : E.Nonempty)
    (P : I → MvPolynomial (Fin 2) ℝ) (hP : ∀ i, P i ≠ 0)
    (hPD : ∀ i, (P i).totalDegree ≤ D)
    (hcover : ∀ w ∈ frontier E, ∃ i, eval w (P i) = 0) :
    AtomRate.accuracy s D ≤ hausdorffDist E GMMCone.fullProjection := by
  classical
  by_contra hn
  have hn' := lt_of_not_ge hn
  choose Q hQP hcoeff hmax hzero using
    (fun i => exists_coefficient_normalization (P i) (hP i))
  have hQD (i) := (hQP i).trans (hPD i)
  obtain ⟨z,hz,hfront,hvalue⟩ := full_family_polynomial_frontier_value s D hcard Q hQD hmax
  have hclose := close_of_hausdorff_lt hE GMMCone.isCompact_fullProjection he GMMCone.fullProjection_nonempty hn'
  obtain ⟨w,hw,hdist⟩ := frontier_near_of_close GMMCone.isCompact_fullProjection.isClosed
    GMMCone.convex_fullProjection hE.isClosed (AtomRate.accuracy_pos s D hD) hclose hfront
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
    have hsmall := AtomRate.accuracy_small s D hD
    linarith only [hc,hh,hj,hdist,hsmall]
  have hwzero : eval w (Q i) = 0 := hzero i w hi
  have hLip := normalized_polynomial_lipschitz (Q i) D (hQD i) (hcoeff i) z w
    (fun j => (hzabs j).trans (by norm_num)) hwabs
  rw [hwzero,sub_zero] at hLip
  have hLip' : |eval z (Q i)| ≤ (Rate.lip D : ℝ)*dist z w := by
    simpa only [Rate.lip,Rate.count,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hLip
  have hLpos : (0 : ℝ) < Rate.lip D := by exact_mod_cast Rate.lip_pos D hD
  have hnear := mul_lt_mul_of_pos_left (show dist z w < 6*AtomRate.accuracy s D by
    simpa only [dist_comm] using hdist) hLpos
  have hid := AtomRate.accuracy_identity s D hD
  have ht := AtomRate.margin_pos s D
  have hv := hvalue i
  nlinarith only [hv,hLip',hnear,hid,ht]

theorem full_atom_format_entropy_gap (s d : ℕ) (E : Set Plane)
    (hE : IsCompact E) (he : E.Nonempty) (hf : HasFormat s d E) :
    AtomRate.accuracy s (max 1 d) ≤ hausdorffDist E GMMCone.fullProjection := by
  classical
  obtain ⟨f,hf,hcard,hdeg⟩ := hf
  let F := f.atoms.filter (fun P => P ≠ 0)
  let I := {P // P ∈ F}
  have hcount : Fintype.card I ≤ s := by
    simpa only [I,Fintype.card_coe] using (Finset.card_filter_le _ _).trans hcard
  apply full_atom_frontier_family_gap s (max 1 d) (le_max_left _ _) hcount E hE he
    (fun i : I => i.val)
  · intro i
    exact (Finset.mem_filter.mp i.property).2
  · intro i
    exact (hdeg i.val (Finset.mem_filter.mp i.property).1).trans (le_max_right _ _)
  · intro w hw
    obtain ⟨P,hPa,hPn,hval⟩ := f.frontier_atom (by simpa only [hf] using hw)
    exact ⟨⟨P,Finset.mem_filter.mpr ⟨hPa,hPn⟩⟩,hval⟩

theorem full_atom_triple_exponential_entropy_gap (s d : ℕ) (E : Set Plane)
    (hE : IsCompact E) (he : E.Nonempty) (hf : HasFormat s d E) :
    Real.exp (-Real.exp (Real.exp (100*((s : ℝ)+1)*(((max 1 d : ℕ) : ℝ)+1)^2))) ≤
      hausdorffDist E GMMCone.fullProjection := by
  have hh := (AtomRate.triple_exponential_floor s (max 1 d) (le_max_left _ _)).trans
    (full_atom_format_entropy_gap s d E hE he hf)
  simpa only [AtomRate.rows,Separated.count,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
    Nat.cast_one,mul_assoc] using hh

theorem full_atom_complexity_lower (s d : ℕ) (E : Set Plane)
    (hE : IsCompact E) (he : E.Nonempty) (hf : HasFormat s d E)
    (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ Real.exp (-Real.exp 1))
    (hclose : hausdorffDist E GMMCone.fullProjection ≤ ε) :
    Real.log (Real.log (Real.log ε⁻¹)) ≤ 100*((s : ℝ)+1)*(((max 1 d : ℕ) : ℝ)+1)^2 := by
  have hlo := (full_atom_triple_exponential_entropy_gap s d E hE he hf).trans hclose
  have hloglo := Real.log_le_log (Real.exp_pos _) hlo
  rw [Real.log_exp] at hloglo
  have hloghi := Real.log_le_log hε hsmall
  rw [Real.log_exp] at hloghi
  have hbase : Real.exp 1 ≤ Real.log ε⁻¹ := by
    rw [Real.log_inv]
    linarith only [hloghi]
  have hpos : 0 < Real.log ε⁻¹ := (Real.exp_pos 1).trans_le hbase
  have hpos2 : 0 < Real.log (Real.log ε⁻¹) := Real.log_pos
    ((Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le hbase)
  have hu : Real.log ε⁻¹ ≤ Real.exp (Real.exp
      (100*((s : ℝ)+1)*(((max 1 d : ℕ) : ℝ)+1)^2)) := by
    rw [Real.log_inv]
    linarith only [hloglo]
  have hu2 := Real.log_le_log hpos hu
  rw [Real.log_exp] at hu2
  have hu3 := Real.log_le_log hpos2 hu2
  rwa [Real.log_exp] at hu3

theorem full_linear_atom_count_lower (s : ℕ) (E : Set Plane)
    (hE : IsCompact E) (he : E.Nonempty) (hf : HasFormat s 1 E)
    (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ Real.exp (-Real.exp 1))
    (hclose : hausdorffDist E GMMCone.fullProjection ≤ ε) :
    Real.log (Real.log (Real.log ε⁻¹))/400-1 ≤ (s : ℝ) := by
  have hh := full_atom_complexity_lower s 1 E hE he hf ε hε hsmall hclose
  norm_num only [max_self,Nat.cast_one,one_add_one_eq_two,pow_two] at hh
  linarith only [hh]

end DiscreteEntropy.Approximation
