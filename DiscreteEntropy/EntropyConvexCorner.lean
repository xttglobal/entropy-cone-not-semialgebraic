/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.EntropyCornerLower

/-! The actual independent-source corner is stable under perturbing its
vertices. Convexity of a one-polynomial approximant supplies the perturbed
triangle without requiring outer containment. -/
noncomputable section
open scoped BigOperators Classical
open Set Metric MvPolynomial
namespace DiscreteEntropy.Approximation.Corner

def perturbedEmbed (v : Fin 3 → Space) (z : Plane) : Space :=
  z 0 • v 0+z 1 • v 1+(1-z 0-z 1) • v 2

def perturbedLinear (v : Fin 3 → Space) (i : Fin 15) : MvPolynomial (Fin 2) ℝ :=
  C (v 2 i)+C (v 0 i-v 2 i)*X 0+C (v 1 i-v 2 i)*X 1

theorem perturbedLinear_eval (v : Fin 3 → Space) (i : Fin 15) (z : Plane) :
    eval z (perturbedLinear v i)=perturbedEmbed v z i := by
  simp [perturbedLinear,perturbedEmbed]
  ring

theorem perturbedLinear_degree (v : Fin 3 → Space) (i : Fin 15) :
    (perturbedLinear v i).totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_add _ _).trans
    apply max_le
    · simp
    · exact (totalDegree_mul _ _).trans (by norm_num only [totalDegree_C,totalDegree_X,zero_add])
  · exact (totalDegree_mul _ _).trans (by norm_num only [totalDegree_C,totalDegree_X,zero_add])

def perturbedRestrict (v : Fin 3 → Space) (P : MvPolynomial (Fin 15) ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  ∑ m ∈ P.support, C (P.coeff m)*∏ i, (perturbedLinear v i)^(m i)

theorem perturbedRestrict_eval (v : Fin 3 → Space)
    (P : MvPolynomial (Fin 15) ℝ) (z : Plane) :
    eval z (perturbedRestrict v P)=eval (perturbedEmbed v z) P := by
  rw [eval_eq' (perturbedEmbed v z) P]
  simp [perturbedRestrict,perturbedLinear_eval]

theorem perturbedRestrict_degree (v : Fin 3 → Space) (P : MvPolynomial (Fin 15) ℝ) :
    (perturbedRestrict v P).totalDegree ≤ P.totalDegree := by
  apply totalDegree_finsetSum_le
  intro m hm
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_C,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ i : Fin 15, m i := by
      apply Finset.sum_le_sum
      intro i _
      exact (totalDegree_pow _ _).trans
        (by simpa using Nat.mul_le_mul_left (m i) (perturbedLinear_degree v i))
    _ ≤ P.totalDegree := by simpa [Finsupp.sum_fintype] using le_totalDegree hm

theorem perturbedEmbed_mem {E : Set Space} (hE : Convex ℝ E)
    (v : Fin 3 → Space) (hv : ∀ i, v i ∈ E) (z : Plane)
    (hx : 0 ≤ z 0) (hy : 0 ≤ z 1) (hs : z 0+z 1 ≤ 1) :
    perturbedEmbed v z ∈ E := by
  let w : Fin 3 → ℝ := ![z 0,z 1,1-z 0-z 1]
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
    intro i _
    fin_cases i
    · exact hx
    · exact hy
    · change 0 ≤ 1-z 0-z 1
      linarith only [hs]
  have hsum : ∑ i : Fin 3, w i=1 := by simp [Fin.sum_univ_succ,w]
  have hh := hE.sum_mem hw hsum (fun i _ => hv i)
  simpa [Fin.sum_univ_succ,w,perturbedEmbed,add_assoc] using hh

theorem perturbedEmbed_distance (v : Fin 3 → Space) (ε : ℝ) (hε : 0 ≤ ε)
    (hv : ∀ i : Fin 3, dist (v i) (ray (i.castLE (by decide : 3 ≤ 4))) ≤ ε)
    (z : Plane) :
    dist (perturbedEmbed v z) (embed z) ≤
      (|z 0|+|z 1|+|1-z 0-z 1|)*ε := by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro j
  have h0 := (dist_le_pi_dist (v 0) (ray 0) j).trans (hv 0)
  have h1 := (dist_le_pi_dist (v 1) (ray 1) j).trans (hv 1)
  have h2 := (dist_le_pi_dist (v 2) (ray 2) j).trans (hv 2)
  simp only [Real.dist_eq] at h0 h1 h2
  have hm0 := mul_le_mul_of_nonneg_left h0 (abs_nonneg (z 0))
  have hm1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (z 1))
  have hm2 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (1-z 0-z 1))
  calc
    _ = |z 0*(v 0 j-ray 0 j)+z 1*(v 1 j-ray 1 j)+
        (1-z 0-z 1)*(v 2 j-ray 2 j)| := by
      simp only [Real.dist_eq,perturbedEmbed,embed,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      congr 1
      ring
    _ ≤ |z 0*(v 0 j-ray 0 j)|+|z 1*(v 1 j-ray 1 j)|+
        |(1-z 0-z 1)*(v 2 j-ray 2 j)| := by
      have ha := abs_add_le (z 0*(v 0 j-ray 0 j)) (z 1*(v 1 j-ray 1 j))
      have hb := abs_add_le (z 0*(v 0 j-ray 0 j)+z 1*(v 1 j-ray 1 j))
        ((1-z 0-z 1)*(v 2 j-ray 2 j))
      linarith only [ha,hb]
    _ ≤ _ := by simp only [abs_mul]; nlinarith only [hm0,hm1,hm2]

theorem perturbedEmbed_corner_distance (v : Fin 3 → Space) (ε : ℝ) (hε : 0 ≤ ε)
    (hv : ∀ i : Fin 3, dist (v i) (ray (i.castLE (by decide : 3 ≤ 4))) ≤ ε)
    (z : Plane) (hx : |z 0| ≤ 1/4) (hy : |z 1| ≤ 1/4) :
    dist (perturbedEmbed v z) (embed z) ≤ 2*ε := by
  have hab : |1-z 0-z 1| ≤ 1+|z 0|+|z 1| := by
    have ha := abs_add_le (1 : ℝ) (-z 0)
    have hb := abs_add_le (1-z 0) (-z 1)
    simp only [← sub_eq_add_neg,abs_one,abs_neg] at ha hb
    linarith only [ha,hb]
  exact (perturbedEmbed_distance v ε hε hv z).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hab,hx,hy]) hε)

theorem ray_normalized (i : Fin 4) : ray i ∈ GMMCone.fullNormalized := by
  refine ⟨ray_mem i,?_⟩
  change entropyCoordinate Finset.univ (ray i)=1
  rw [ray_coordinate]
  simp

/-- Convexity replaces outer containment, with an explicit factor-four loss. -/
theorem full_base_one_polynomial_convex_gap (P : MvPolynomial (Fin 15) ℝ) (D : ℕ)
    (hD : P.totalDegree ≤ D)
    (hcompact : IsCompact {h : Space | eval h P ≤ 0})
    (hne : ({h : Space | eval h P ≤ 0} : Set Space).Nonempty)
    (hconvex : Convex ℝ {h : Space | eval h P ≤ 0}) :
    errorFloor D/4 ≤ hausdorffDist {h : Space | eval h P ≤ 0} GMMCone.fullNormalized := by
  let E : Set Space := {h | eval h P ≤ 0}
  let ε := errorFloor D/4
  have hε : 0 < ε := div_pos (Real.exp_pos _) (by norm_num)
  have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded hne
    (show GMMCone.fullNormalized.Nonempty from ⟨ray 0,ray_normalized 0⟩)
    hcompact.isBounded GMMCone.isCompact_fullNormalized.isBounded
  by_contra hn
  have hclose : hausdorffDist E GMMCone.fullNormalized < ε := lt_of_not_ge hn
  have hvertices : ∀ i : Fin 3, ∃ v ∈ E,
      dist v (ray (i.castLE (by decide : 3 ≤ 4))) < ε := by
    intro i
    obtain ⟨v,hv,hd⟩ := exists_dist_lt_of_hausdorffDist_lt'
      (ray_normalized (i.castLE (by decide : 3 ≤ 4))) hclose hfin
    exact ⟨v,hv,by simpa only [dist_comm] using hd⟩
  choose v hvmem hvdist using hvertices
  have hv : ∀ i : Fin 3, dist (v i) (ray (i.castLE (by decide : 3 ≤ 4))) ≤ ε :=
    fun i => (hvdist i).le
  by_cases hzero : perturbedRestrict v P=0
  · have hz : perturbedEmbed v ![-1,0] ∈ E := by
      change eval (perturbedEmbed v ![-1,0]) P ≤ 0
      rw [← perturbedRestrict_eval,hzero]
      simp
    obtain ⟨b,hb,hdb⟩ := exists_dist_lt_of_hausdorffDist_lt hz hclose hfin
    have hfar := embed_distance ![-1,0] b hb 0
    norm_num only [Matrix.cons_val_zero,neg_neg] at hfar
    have hd := perturbedEmbed_distance v ε hε.le hv ![-1,0]
    norm_num at hd
    have htri := dist_triangle (embed ![-1,0]) (perturbedEmbed v ![-1,0]) b
    rw [dist_comm (embed ![-1,0]) (perturbedEmbed v ![-1,0])] at htri
    have hfloor := errorFloor_le_one D
    dsimp [ε] at *
    linarith only [hfar,hd,htri,hdb,hfloor]
  obtain ⟨t,sx,sy,ht,ht1,hfloor,hx,hy,hneg,hpoly⟩ :=
    polynomial_corner_witness (perturbedRestrict v P) hzero D
      ((perturbedRestrict_degree v P).trans hD)
  have htp : t^(D+1) ≤ t := by
    have hp : t^D ≤ 1 := pow_le_one₀ ht.le (show t ≤ 1 by linarith only [ht1])
    simpa only [pow_succ,one_mul] using mul_le_mul_of_nonneg_right hp ht.le
  have hins : perturbedEmbed v ![t,t^(D+1)] ∈ E :=
    perturbedEmbed_mem hconvex v hvmem _ ht.le (pow_nonneg ht.le _) (by
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
      linarith only [htp,ht1])
  have hpol : eval ![t,t^(D+1)] (perturbedRestrict v P) ≤ 0 := by
    rw [perturbedRestrict_eval]
    exact hins
  let z : Plane := ![sx*t,sy*t^(D+1)]
  have hz : perturbedEmbed v z ∈ E := by
    change eval (perturbedEmbed v z) P ≤ 0
    rw [← perturbedRestrict_eval]
    exact (hpoly hpol).le
  obtain ⟨b,hb,hdb⟩ := exists_dist_lt_of_hausdorffDist_lt hz hclose hfin
  have hfar : errorFloor D ≤ dist (embed z) b := by
    rcases hneg with hneg | hneg
    · have hd := embed_distance z b hb 0
      simp only [z,Matrix.cons_val_zero,hneg,neg_one_mul,neg_neg] at hd
      simpa only [z,hneg,neg_one_mul] using hfloor.trans (htp.trans hd)
    · have hd := embed_distance z b hb 1
      simp only [z,Matrix.cons_val_one,Matrix.cons_val_fin_one,hneg,neg_one_mul,neg_neg] at hd
      simpa only [z,hneg,neg_one_mul] using hfloor.trans hd
  have hzx : |z 0| ≤ 1/4 := by simpa [z,abs_mul,hx,abs_of_pos ht] using ht1
  have hzy : |z 1| ≤ 1/4 := by
    simpa [z,abs_mul,hy,abs_of_nonneg (pow_nonneg ht.le (D+1))] using htp.trans ht1
  have hd := perturbedEmbed_corner_distance v ε hε.le hv z hzx hzy
  have htri := dist_triangle (embed z) (perturbedEmbed v z) b
  rw [dist_comm (embed z) (perturbedEmbed v z)] at htri
  dsimp [ε] at *
  linarith only [hfar,hd,htri,hdb,hε]

theorem full_base_one_polynomial_convex_complexity
    (P : MvPolynomial (Fin 15) ℝ) (D : ℕ) (hD : P.totalDegree ≤ D)
    (hcompact : IsCompact {h : Space | eval h P ≤ 0})
    (hne : ({h : Space | eval h P ≤ 0} : Set Space).Nonempty)
    (hconvex : Convex ℝ {h : Space | eval h P ≤ 0})
    (ε : ℝ) (hε : 0 < ε)
    (herror : hausdorffDist {h : Space | eval h P ≤ 0} GMMCone.fullNormalized ≤ ε) :
    Real.log ε⁻¹ ≤ 18*((D : ℝ)+1)^6 := by
  have hh := (full_base_one_polynomial_convex_gap P D hD hcompact hne hconvex).trans herror
  have he := exponential_floor_le D
  have hbound : Real.exp (-16*((D : ℝ)+1)^6) ≤ 4*ε := by linarith only [hh,he]
  have hl := Real.log_le_log (Real.exp_pos _) hbound
  rw [Real.log_exp,Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hε.ne'] at hl
  have hlog : Real.log 4 ≤ 2 := by
    have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have hid : Real.log 4=2*Real.log 2 := by
      rw [show (4 : ℝ)=2^2 by norm_num,Real.log_pow]
      norm_num
    linarith only [htwo,hid]
  have hp : (1 : ℝ) ≤ ((D : ℝ)+1)^6 := one_le_pow₀ (by
    have := Nat.cast_nonneg (α := ℝ) D
    linarith)
  rw [Real.log_inv]
  linarith only [hl,hlog,hp]

theorem full_base_one_polynomial_convex_exponential_gap
    (P : MvPolynomial (Fin 15) ℝ) (D : ℕ) (hD : P.totalDegree ≤ D)
    (hcompact : IsCompact {h : Space | eval h P ≤ 0})
    (hne : ({h : Space | eval h P ≤ 0} : Set Space).Nonempty)
    (hconvex : Convex ℝ {h : Space | eval h P ≤ 0}) :
    Real.exp (-18*((D : ℝ)+1)^6) ≤
      hausdorffDist {h : Space | eval h P ≤ 0} GMMCone.fullNormalized := by
  let δ := hausdorffDist {h : Space | eval h P ≤ 0} GMMCone.fullNormalized
  have hd : 0 < δ := (div_pos (Real.exp_pos _) (by norm_num : (0 : ℝ) < 4)).trans_le
    (full_base_one_polynomial_convex_gap P D hD hcompact hne hconvex)
  have hh := full_base_one_polynomial_convex_complexity P D hD hcompact hne hconvex δ hd le_rfl
  rw [Real.log_inv] at hh
  have he := Real.exp_le_exp.mpr (show -18*((D : ℝ)+1)^6 ≤ Real.log δ by linarith only [hh])
  simpa only [Real.exp_log hd] using he

end DiscreteEntropy.Approximation.Corner
