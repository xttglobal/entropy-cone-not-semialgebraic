/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.CornerSignGrid
import DiscreteEntropy.EntropyConvexCorner

/-! Exponential-in-degree obstructions for the actual normalized entropy base. -/
noncomputable section
open scoped BigOperators Classical
open Set Metric MvPolynomial
namespace DiscreteEntropy.Approximation.Corner.SignGrid

theorem outer_polynomial_far_point (P : MvPolynomial (Fin 15) ℝ) (d : ℕ)
    (hd : P.totalDegree≤d)
    (houter : GMMCone.fullNormalized ⊆ {h : Space | eval h P≤0}) :
    ∃ z : Space, eval z P≤0 ∧ ∀ h ∈ GMMCone.fullNormalized, errorFloor d≤dist z h := by
  obtain ⟨z,_,_,hneg,hz⟩ := polynomial_corner (restrict P) d ((restrict_degree P).trans hd) (by
    intro x y hx hy hxy
    rw [restrict_eval]
    exact houter (embed_mem ![x,y] hx hy hxy))
  refine ⟨embed z,by rwa [← restrict_eval],?_⟩
  intro h hh
  rcases hneg with hneg | hneg
  · have he := embed_distance z h hh 0
    linarith only [hneg,he]
  · have he := embed_distance z h hh 1
    linarith only [hneg,he]

theorem full_base_one_polynomial_outer_gap (P : MvPolynomial (Fin 15) ℝ) (d : ℕ)
    (hd : P.totalDegree≤d)
    (hcompact : IsCompact {h : Space | eval h P≤0})
    (houter : GMMCone.fullNormalized ⊆ {h : Space | eval h P≤0}) :
    errorFloor d≤hausdorffDist {h : Space | eval h P≤0} GMMCone.fullNormalized := by
  have hBn : GMMCone.fullNormalized.Nonempty := ⟨ray 0,ray_normalized 0⟩
  have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded (hBn.mono houter) hBn
    hcompact.isBounded GMMCone.isCompact_fullNormalized.isBounded
  obtain ⟨z,hz,hfar⟩ := outer_polynomial_far_point P d hd houter
  by_contra hn
  obtain ⟨h,hh,he⟩ := exists_dist_lt_of_hausdorffDist_lt
    (s := {h : Space | eval h P≤0}) (t := GMMCone.fullNormalized) hz (lt_of_not_ge hn) hfin
  exact (not_lt_of_ge (hfar h hh)) he

/-- Convexity of the sublevel replaces containment, with a factor-four loss. -/
theorem full_base_one_polynomial_convex_gap (P : MvPolynomial (Fin 15) ℝ) (d : ℕ)
    (hd : P.totalDegree≤d)
    (hcompact : IsCompact {h : Space | eval h P≤0})
    (hne : ({h : Space | eval h P≤0} : Set Space).Nonempty)
    (hconvex : Convex ℝ {h : Space | eval h P≤0}) :
    errorFloor d/4≤hausdorffDist {h : Space | eval h P≤0} GMMCone.fullNormalized := by
  let E : Set Space := {h | eval h P≤0}
  let ε := errorFloor d/4
  have hε : 0<ε := div_pos (errorFloor_pos d) (by norm_num)
  have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded hne
    (show GMMCone.fullNormalized.Nonempty from ⟨ray 0,ray_normalized 0⟩)
    hcompact.isBounded GMMCone.isCompact_fullNormalized.isBounded
  by_contra hn
  have hclose : hausdorffDist E GMMCone.fullNormalized<ε := lt_of_not_ge hn
  have hvertices : ∀ i : Fin 3, ∃ v ∈ E,
      dist v (ray (i.castLE (by decide : 3≤4)))<ε := by
    intro i
    obtain ⟨v,hv,he⟩ := exists_dist_lt_of_hausdorffDist_lt'
      (ray_normalized (i.castLE (by decide : 3≤4))) hclose hfin
    exact ⟨v,hv,by simpa only [dist_comm] using he⟩
  choose v hvmem hvdist using hvertices
  have hv : ∀ i : Fin 3, dist (v i) (ray (i.castLE (by decide : 3≤4)))≤ε := fun i => (hvdist i).le
  obtain ⟨z,hz0,hz1,hneg,hz⟩ := polynomial_corner (perturbedRestrict v P) d
    ((perturbedRestrict_degree v P).trans hd) (by
      intro x y hx hy hxy
      rw [perturbedRestrict_eval]
      exact perturbedEmbed_mem hconvex v hvmem ![x,y] hx hy hxy)
  have hzE : perturbedEmbed v z ∈ E := by
    change eval (perturbedEmbed v z) P≤0
    rwa [← perturbedRestrict_eval]
  obtain ⟨b,hb,hdb⟩ := exists_dist_lt_of_hausdorffDist_lt hzE hclose hfin
  have hfar : errorFloor d≤dist (embed z) b := by
    rcases hneg with hneg | hneg
    · have he := embed_distance z b hb 0
      linarith only [hneg,he]
    · have he := embed_distance z b hb 1
      linarith only [hneg,he]
  have he := perturbedEmbed_corner_distance v ε hε.le hv z hz0 hz1
  have htri := dist_triangle (embed z) (perturbedEmbed v z) b
  rw [dist_comm (embed z) (perturbedEmbed v z)] at htri
  dsimp [ε] at *
  linarith only [hfar,he,htri,hdb,hε]

theorem exponential_floor_le (d : ℕ) :
    Real.exp (-8*((d : ℝ)+1))≤errorFloor d/4 := by
  have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)
  have htwoD := mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (α := ℝ) d)
  have hlog : Real.log (16*(256 : ℝ)^d)≤8*((d : ℝ)+1) := by
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,
      show (16 : ℝ)=2^4 by norm_num,show (256 : ℝ)=2^8 by norm_num,
      Real.log_pow,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    nlinarith only [htwo,htwoD]
  calc
    _ ≤ Real.exp (-Real.log (16*(256 : ℝ)^d)) := Real.exp_le_exp.mpr (by linarith only [hlog])
    _ = (16*(256 : ℝ)^d)⁻¹ := by rw [Real.exp_neg,Real.exp_log (by positivity)]
    _ = errorFloor d/4 := by unfold errorFloor; ring

theorem full_base_one_polynomial_outer_exponential_gap
    (P : MvPolynomial (Fin 15) ℝ) (d : ℕ) (hd : P.totalDegree≤d)
    (hcompact : IsCompact {h : Space | eval h P≤0})
    (houter : GMMCone.fullNormalized ⊆ {h : Space | eval h P≤0}) :
    Real.exp (-8*((d : ℝ)+1))≤
      hausdorffDist {h : Space | eval h P≤0} GMMCone.fullNormalized := by
  have hh := full_base_one_polynomial_outer_gap P d hd hcompact houter
  have he := exponential_floor_le d
  have hp := errorFloor_pos d
  linarith only [hh,he,hp]

theorem full_base_one_polynomial_outer_complexity
    (P : MvPolynomial (Fin 15) ℝ) (d : ℕ) (hd : P.totalDegree≤d)
    (hcompact : IsCompact {h : Space | eval h P≤0})
    (houter : GMMCone.fullNormalized ⊆ {h : Space | eval h P≤0})
    (ε : ℝ) (_hε : 0<ε)
    (herror : hausdorffDist {h : Space | eval h P≤0} GMMCone.fullNormalized≤ε) :
    Real.log ε⁻¹≤8*((d : ℝ)+1) := by
  have hh := Real.log_le_log (Real.exp_pos _)
    ((full_base_one_polynomial_outer_exponential_gap P d hd hcompact houter).trans herror)
  rw [Real.log_exp] at hh
  rw [Real.log_inv]
  linarith only [hh]

theorem full_base_one_polynomial_convex_exponential_gap
    (P : MvPolynomial (Fin 15) ℝ) (d : ℕ) (hd : P.totalDegree≤d)
    (hcompact : IsCompact {h : Space | eval h P≤0})
    (hne : ({h : Space | eval h P≤0} : Set Space).Nonempty)
    (hconvex : Convex ℝ {h : Space | eval h P≤0}) :
    Real.exp (-8*((d : ℝ)+1))≤
      hausdorffDist {h : Space | eval h P≤0} GMMCone.fullNormalized :=
  (exponential_floor_le d).trans (full_base_one_polynomial_convex_gap P d hd hcompact hne hconvex)

theorem full_base_one_polynomial_convex_complexity
    (P : MvPolynomial (Fin 15) ℝ) (d : ℕ) (hd : P.totalDegree≤d)
    (hcompact : IsCompact {h : Space | eval h P≤0})
    (hne : ({h : Space | eval h P≤0} : Set Space).Nonempty)
    (hconvex : Convex ℝ {h : Space | eval h P≤0})
    (ε : ℝ) (_hε : 0<ε)
    (herror : hausdorffDist {h : Space | eval h P≤0} GMMCone.fullNormalized≤ε) :
    Real.log ε⁻¹≤8*((d : ℝ)+1) := by
  have hh := Real.log_le_log (Real.exp_pos _)
    ((full_base_one_polynomial_convex_exponential_gap P d hd hcompact hne hconvex).trans herror)
  rw [Real.log_exp] at hh
  rw [Real.log_inv]
  linarith only [hh]

end DiscreteEntropy.Approximation.Corner.SignGrid
