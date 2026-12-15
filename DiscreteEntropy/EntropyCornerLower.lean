/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.CornerPolynomial
import DiscreteEntropy.FullBaseUpper
import DiscreteEntropy.LocalEntropyExamples

/-! A stronger degree obstruction for one-polynomial OUTER approximations
of the full entropy base. The witness uses actual independent-source rays.
This does not assert a matching rate for arbitrary Boolean approximants. -/
noncomputable section
open scoped BigOperators Classical
open Set Metric MvPolynomial
open Foundations.Entropy Foundations.Entropy.FiniteLaw
namespace DiscreteEntropy.Approximation.Corner

abbrev Space := Fin 15 → ℝ

def ray (i : Fin 4) : Space := encode15 (fun s => if i ∈ s then 1 else 0)

theorem ray_mem (i : Fin 4) : ray i ∈ AlmostEntropicCone := by
  let p : FiniteLaw ℕ := uniform {0,1} (by simp)
  have hp : entropy p=Real.log 2 := by simp [p]
  have he : encode15 (entropyProfile (LocalExamples.isolatedLaw p i))=
      Real.log 2 • ray i := by
    ext j
    simp [encode15,ray,LocalExamples.isolated_entropy,hp]
  have hh : encode15 (entropyProfile (LocalExamples.isolatedLaw p i)) ∈ AlmostEntropicCone :=
    subset_closure ⟨entropyProfile (LocalExamples.isolatedLaw p i),
      entropyProfile_mem_entropic _,rfl⟩
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs := almostEntropicCone_smul hh (inv_nonneg.mpr hlog.le)
  rw [he,smul_smul,inv_mul_cancel₀ hlog.ne',one_smul] at hs
  exact hs

theorem ray_coordinate (i : Fin 4) (s : Coordinate) :
    entropyCoordinate s (ray i) = if i ∈ s then 1 else 0 := by
  have hz : (fun s : Coordinate => if i ∈ s then (1 : ℝ) else 0) ∅=0 := by simp
  rw [entropyCoordinate_apply,ray,decode15_encode15 hz]

def embed (z : Plane) : Space := z 0 • ray 0+z 1 • ray 1+(1-z 0-z 1) • ray 2

theorem embed_singleton (z : Plane) (i : Fin 2) :
    entropyCoordinate {(i.castLE (by decide : 2 ≤ 4))} (embed z)=z i := by
  fin_cases i
  · change entropyCoordinate ({0} : Coordinate) (embed z)=z 0
    simp only [embed,map_add,map_smul,smul_eq_mul,ray_coordinate]
    norm_num [Fin.ext_iff]
  · change entropyCoordinate ({1} : Coordinate) (embed z)=z 1
    simp only [embed,map_add,map_smul,smul_eq_mul,ray_coordinate]
    norm_num [Fin.ext_iff]

theorem embed_mem (z : Plane) (hx : 0 ≤ z 0) (hy : 0 ≤ z 1)
    (hs : z 0+z 1 ≤ 1) : embed z ∈ GMMCone.fullNormalized := by
  constructor
  · exact almostEntropicCone_add
      (almostEntropicCone_add (almostEntropicCone_smul (ray_mem 0) hx)
        (almostEntropicCone_smul (ray_mem 1) hy))
      (almostEntropicCone_smul (ray_mem 2) (by linarith only [hs]))
  · simp only [GMMCone.total,embed,map_add,map_smul,smul_eq_mul,ray_coordinate,Finset.mem_univ,ite_true]
    ring

theorem coordinate_dist (x y : Space) (i : Fin 4) :
    |entropyCoordinate {i} x-entropyCoordinate {i} y| ≤ dist x y := by
  let j : Fin 15 := coordinate15Equiv ⟨{i},by simp⟩
  have hh := dist_le_pi_dist x y j
  simpa [Real.dist_eq,entropyCoordinate_apply,decode15,extend15,j] using hh

theorem embed_distance (z : Plane) (h : Space) (hh : h ∈ GMMCone.fullNormalized)
    (i : Fin 2) : -z i ≤ dist (embed z) h := by
  have hn := (GMMCone.entropy_bounds hh.1 {(i.castLE (by decide : 2 ≤ 4))}).1
  have hd := coordinate_dist (embed z) h (i.castLE (by decide : 2 ≤ 4))
  rw [embed_singleton] at hd
  have hlo := (abs_le.mp hd).1
  linarith only [hn,hlo]

def linear (i : Fin 15) : MvPolynomial (Fin 2) ℝ :=
  C (ray 2 i)+C (ray 0 i-ray 2 i)*X 0+C (ray 1 i-ray 2 i)*X 1

theorem linear_eval (i : Fin 15) (z : Plane) : eval z (linear i)=embed z i := by
  simp [linear,embed]
  ring

theorem linear_degree (i : Fin 15) : (linear i).totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_add _ _).trans
    apply max_le
    · simp
    · exact (totalDegree_mul _ _).trans (by norm_num only [totalDegree_C,totalDegree_X,zero_add])
  · exact (totalDegree_mul _ _).trans (by norm_num only [totalDegree_C,totalDegree_X,zero_add])

def restrict (P : MvPolynomial (Fin 15) ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ m ∈ P.support, C (P.coeff m)*∏ i, (linear i)^(m i)

theorem restrict_eval (P : MvPolynomial (Fin 15) ℝ) (z : Plane) :
    eval z (restrict P)=eval (embed z) P := by
  rw [eval_eq' (embed z) P]
  simp [restrict,linear_eval]

theorem restrict_degree (P : MvPolynomial (Fin 15) ℝ) :
    (restrict P).totalDegree ≤ P.totalDegree := by
  apply totalDegree_finsetSum_le
  intro m hm
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_C,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ i : Fin 15, m i := by
      apply Finset.sum_le_sum
      intro i _
      exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (linear_degree i))
    _ ≤ P.totalDegree := by simpa [Finsupp.sum_fintype] using le_totalDegree hm

theorem errorFloor_le_one (D : ℕ) : errorFloor D ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have hlog : 0 ≤ Real.log (4*((D+1 : ℕ)^2) : ℝ) := Real.log_nonneg (by
    have hh : (1 : ℝ) ≤ (D+1 : ℕ)^2 := by exact_mod_cast (show 1 ≤ (D+1)^2 from one_le_pow₀ (by omega : 1 ≤ D+1))
    linarith only [hh])
  have hh : 0 ≤ ((3*((D+1 : ℕ)^2)^2+1 : ℕ) : ℝ)*Real.log (4*((D+1 : ℕ)^2) : ℝ)*(D+1) := by positivity
  nlinarith only [hh]

/-- Containment forces an accepted point at explicit distance from the base. -/
theorem outer_polynomial_far_point (P : MvPolynomial (Fin 15) ℝ) (D : ℕ)
    (hD : P.totalDegree ≤ D)
    (houter : GMMCone.fullNormalized ⊆ {h : Space | eval h P ≤ 0}) :
    ∃ z : Space, eval z P ≤ 0 ∧
      ∀ h ∈ GMMCone.fullNormalized, errorFloor D ≤ dist z h := by
  by_cases hzero : restrict P=0
  · refine ⟨embed ![-1,0],?_,?_⟩
    · rw [← restrict_eval,hzero]
      simp
    · intro h hh
      have hd := embed_distance ![-1,0] h hh 0
      simp only [Matrix.cons_val_zero,neg_neg] at hd
      exact (errorFloor_le_one D).trans hd
  obtain ⟨t,sx,sy,ht,ht1,hfloor,hx,hy,hneg,hpoly⟩ :=
    polynomial_corner_witness (restrict P) hzero D ((restrict_degree P).trans hD)
  have htp : t^(D+1) ≤ t := by
    have hp : t^D ≤ 1 := pow_le_one₀ ht.le (show t ≤ 1 by linarith only [ht1])
    simpa only [pow_succ,one_mul] using mul_le_mul_of_nonneg_right hp ht.le
  have hins : embed ![t,t^(D+1)] ∈ GMMCone.fullNormalized :=
    embed_mem _ ht.le (pow_nonneg ht.le _) (by
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
      linarith only [htp,ht1])
  have hpol : eval ![t,t^(D+1)] (restrict P) ≤ 0 := by
    rw [restrict_eval]
    exact houter hins
  refine ⟨embed ![sx*t,sy*t^(D+1)],?_,?_⟩
  · rw [← restrict_eval]
    exact (hpoly hpol).le
  · intro h hh
    rcases hneg with rfl | rfl
    · have hd := embed_distance ![-1*t,sy*t^(D+1)] h hh 0
      simp only [Matrix.cons_val_zero,neg_one_mul,neg_neg] at hd
      simpa only [neg_one_mul] using hfloor.trans (htp.trans hd)
    · have hd := embed_distance ![sx*t,-1*t^(D+1)] h hh 1
      simp only [Matrix.cons_val_one,Matrix.cons_val_fin_one,neg_one_mul,neg_neg] at hd
      simpa only [neg_one_mul] using hfloor.trans hd

theorem full_base_one_polynomial_outer_gap (P : MvPolynomial (Fin 15) ℝ) (D : ℕ)
    (hD : P.totalDegree ≤ D)
    (hcompact : IsCompact {h : Space | eval h P ≤ 0})
    (houter : GMMCone.fullNormalized ⊆ {h : Space | eval h P ≤ 0}) :
    errorFloor D ≤ hausdorffDist {h : Space | eval h P ≤ 0} GMMCone.fullNormalized := by
  have hBn : GMMCone.fullNormalized.Nonempty :=
    ⟨embed 0,embed_mem 0 (by norm_num) (by norm_num) (by norm_num)⟩
  have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded (hBn.mono houter) hBn
    hcompact.isBounded GMMCone.isCompact_fullNormalized.isBounded
  obtain ⟨z,hz,hfar⟩ := outer_polynomial_far_point P D hD houter
  by_contra hn
  obtain ⟨h,hh,hd⟩ := exists_dist_lt_of_hausdorffDist_lt (s := {h : Space | eval h P ≤ 0}) (t := GMMCone.fullNormalized) hz (lt_of_not_ge hn) hfin
  exact (not_lt_of_ge (hfar h hh)) hd

theorem exponential_floor_le (D : ℕ) :
    Real.exp (-16*((D : ℝ)+1)^6) ≤ errorFloor D := by
  have hx : (1 : ℝ) ≤ D+1 := by have := Nat.cast_nonneg (α := ℝ) D; linarith
  have hx0 : (0 : ℝ) ≤ D+1 := by positivity
  have h4 : (1 : ℝ) ≤ ((D : ℝ)+1)^4 := one_le_pow₀ hx
  have hlog : Real.log (4*((D : ℝ)+1)^2) ≤ 4*((D : ℝ)+1) := by
    have he : (4*((D : ℝ)+1)^2)=(2*((D : ℝ)+1))^2 := by ring
    rw [he,Real.log_pow]
    have hh := Real.log_le_sub_one_of_pos (show 0 < 2*((D : ℝ)+1) by positivity)
    norm_num only [Nat.cast_ofNat]
    linarith only [hh]
  have hA : 3*((D : ℝ)+1)^4+1 ≤ 4*((D : ℝ)+1)^4 := by linarith only [h4]
  have hlog0 : 0 ≤ Real.log (4*((D : ℝ)+1)^2) :=
    Real.log_nonneg (by nlinarith only [hx,sq_nonneg ((D : ℝ)+1-1)])
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul hA hlog hlog0 (by positivity : 0 ≤ 4*((D : ℝ)+1)^4)) hx0
  have hbound : (3*((D : ℝ)+1)^4+1)*Real.log (4*((D : ℝ)+1)^2)*((D : ℝ)+1)
      ≤ 16*((D : ℝ)+1)^6 := by nlinarith only [hh]
  apply Real.exp_le_exp.mpr
  push_cast
  nlinarith only [hbound]

theorem full_base_one_polynomial_outer_exponential_gap
    (P : MvPolynomial (Fin 15) ℝ) (D : ℕ) (hD : P.totalDegree ≤ D)
    (hcompact : IsCompact {h : Space | eval h P ≤ 0})
    (houter : GMMCone.fullNormalized ⊆ {h : Space | eval h P ≤ 0}) :
    Real.exp (-16*((D : ℝ)+1)^6) ≤
      hausdorffDist {h : Space | eval h P ≤ 0} GMMCone.fullNormalized :=
  (exponential_floor_le D).trans (full_base_one_polynomial_outer_gap P D hD hcompact houter)

theorem full_base_one_polynomial_outer_complexity
    (P : MvPolynomial (Fin 15) ℝ) (D : ℕ) (hD : P.totalDegree ≤ D)
    (hcompact : IsCompact {h : Space | eval h P ≤ 0})
    (houter : GMMCone.fullNormalized ⊆ {h : Space | eval h P ≤ 0})
    (ε : ℝ) (_hε : 0 < ε)
    (herror : hausdorffDist {h : Space | eval h P ≤ 0} GMMCone.fullNormalized ≤ ε) :
    Real.log ε⁻¹ ≤ 16*((D : ℝ)+1)^6 := by
  have hh := Real.log_le_log (Real.exp_pos _)
    ((full_base_one_polynomial_outer_exponential_gap P D hD hcompact houter).trans herror)
  rw [Real.log_exp] at hh
  rw [Real.log_inv]
  linarith only [hh]

end DiscreteEntropy.Approximation.Corner
