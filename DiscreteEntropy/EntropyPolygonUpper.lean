/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.ConvexPolygonNet
import DiscreteEntropy.EntropyApproximation

/-! Linear-description outer approximants with inverse-square accuracy.
All sets and coefficients are literal; selecting supporting points is existential. -/
noncomputable section
open Set Metric MvPolynomial
namespace DiscreteEntropy.Approximation.Polygon

def halfspacePolynomial (v p : Plane) : MvPolynomial (Fin 2) ℝ :=
  C (v 0)*X 0+C (v 1)*X 1+C (-dot v p)

theorem eval_halfspace (v p x : Plane) :
    eval x (halfspacePolynomial v p) = dot v (x-p) := by
  simp [halfspacePolynomial,dot]
  ring

theorem halfspace_degree (v p : Plane) : (halfspacePolynomial v p).totalDegree ≤ 1 := by
  have h (i : Fin 2) : (C (v i)*X i : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
    exact (totalDegree_mul _ _).trans (by simp)
  unfold halfspacePolynomial
  apply (totalDegree_add _ _).trans
  apply max_le
  · exact (totalDegree_add _ _).trans (max_le (h 0) (h 1))
  · simp

theorem finite_linear_format (F : Finset (MvPolynomial (Fin 2) ℝ))
    (hdeg : ∀ P ∈ F, P.totalDegree ≤ 1) :
    HasFormat (F.card+1) 1 {x : Plane | ∀ P ∈ F, eval x P ≤ 0} := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨Formula.compl (Formula.positive 0),?_,by simp [Formula.atoms],?_⟩
    · ext x; simp [Formula.realize]
    · intro P hP
      have hP0 : P = 0 := by simpa [Formula.atoms] using hP
      subst P; simp
  | @insert P F hPF ih =>
    obtain ⟨f,hf,hcard,hdegree⟩ := ih (fun Q hQ => hdeg Q (Finset.mem_insert_of_mem hQ))
    refine ⟨Formula.compl (Formula.union (Formula.positive P) (Formula.compl f)),?_,?_,?_⟩
    · ext x
      simp [Formula.realize,hf,not_lt]
    · have hc := Finset.card_union_le ({P} : Finset _) f.atoms
      simp only [Finset.card_singleton] at hc
      simp only [Formula.atoms,Finset.card_insert_of_notMem hPF]
      omega
    · intro Q hQ
      rcases Finset.mem_union.mp hQ with hQ | hQ
      · have hQP : Q = P := Finset.mem_singleton.mp hQ
        subst Q; exact hdeg P (Finset.mem_insert_self _ _)
      · exact hdegree Q hQ

/-- Every nonempty compact convex subset of the unit square has an outer
approximation of radius 1/q^2 using at most 24*q+5 affine-linear atoms. -/
theorem convex_square_polygon_upper (S : Set Plane) (hS : IsCompact S)
    (hne : S.Nonempty) (hc : Convex ℝ S)
    (hbox : ∀ z ∈ S, ∀ i, 0 ≤ z i ∧ z i ≤ 1) (q : ℕ) (hq : 1 ≤ q) :
    ∃ E : Set Plane, IsCompact E ∧ E.Nonempty ∧ Convex ℝ E ∧ S ⊆ E ∧
      HasFormat (24*q+5) 1 E ∧ hausdorffDist E S ≤ ((q : ℝ)⁻¹)^2 := by
  classical
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let δ : ℝ := (q : ℝ)⁻¹
  have hδ : 0 < δ := inv_pos.mpr hqR
  have hδ1 : δ ≤ 1 := (inv_le_one₀ hqR).mpr hq1
  have hnorm (p : Plane) (hp : p ∈ S) : ‖p‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    rw [Real.norm_eq_abs,abs_of_nonneg (hbox p hp i).1]
    exact (hbox p hp i).2
  choose p hp hs using (fun i : GridIndex q => exists_support S hS hne hc (gridPoint q i))
  let E : Set Plane := {x | ∀ i : GridIndex q, dot (gridPoint q i-p i) (x-p i) ≤ 0}
  have hsub : S ⊆ E := by
    intro x hx i
    exact hs i x hx
  have hnear (x : Plane) (hx : x ∈ E) : ∃ z ∈ S, dist x z ≤ δ^2 := by
    obtain ⟨z,hz,hzsupport⟩ := exists_support S hS hne hc x
    refine ⟨z,hz,?_⟩
    by_cases hzero : x-z = 0
    · have hEq : x = z := sub_eq_zero.mp hzero
      simp only [hEq,dist_self]
      exact sq_nonneg δ
    obtain ⟨a,ha,houter,hfar⟩ := ray_outer_square z (x-z) (hnorm z hz) hzero
    obtain ⟨i,hi⟩ := grid_near_boundary q hq (z+a • (x-z)) houter
    have hsign : dot (x-z) (p i-z) ≤ 0 := hzsupport (p i) (hp i)
    have hid₁ : a • (x-z)+(gridPoint q i-(z+a • (x-z)))-(p i-z) = gridPoint q i-p i := by abel
    have hid₂ : x-z-(p i-z) = x-p i := by abel
    have hiSupport : dot
        (a • (x-z)+(gridPoint q i-(z+a • (x-z)))-(p i-z)) (x-z-(p i-z)) ≤ 0 := by
      rw [hid₁,hid₂]
      exact hx i
    have hbound := support_error a δ (x-z) (gridPoint q i-(z+a • (x-z)))
      (p i-z) ha.le hδ.le hδ1 hfar hi hsign hiSupport
    calc
      dist x z = ‖x-z‖ := dist_eq_norm _ _
      _ ≤ euclid (x-z) := norm_le_euclid _
      _ ≤ δ^2/4 := hbound
      _ ≤ δ^2 := by nlinarith only [sq_nonneg δ]
  have hclosed : IsClosed E := by
    simp only [E,setOf_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_le _ continuous_const
    dsimp [dot]
    fun_prop
  have hcompact : IsCompact E := by
    apply (isCompact_closedBall (0 : Plane) 2).of_isClosed_subset hclosed
    intro x hx
    obtain ⟨z,hz,hd⟩ := hnear x hx
    have htri : ‖x‖ ≤ dist x z+‖z‖ := by
      simpa only [dist_eq_norm,sub_add_cancel] using norm_add_le (x-z) z
    have hz1 := hnorm z hz
    have hsq : δ^2 ≤ 1 := pow_le_one₀ hδ.le hδ1
    rw [mem_closedBall,dist_zero_right]
    linarith only [htri,hd,hz1,hsq]
  have hconvex : Convex ℝ E := by
    intro x hx y hy a b ha hb hab i
    have heq : dot (gridPoint q i-p i) (a • x+b • y-p i) =
        a*dot (gridPoint q i-p i) (x-p i)+b*dot (gridPoint q i-p i) (y-p i) := by
      simp only [dot,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      linear_combination ((gridPoint q i 0-p i 0)*p i 0+(gridPoint q i 1-p i 1)*p i 1)*hab
    rw [heq]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx i))
      (mul_nonpos_of_nonneg_of_nonpos hb (hy i))
  let F := Finset.univ.image (fun i : GridIndex q => halfspacePolynomial (gridPoint q i-p i) (p i))
  have hformat : HasFormat (F.card+1) 1 E := by
    have hd : ∀ P ∈ F, P.totalDegree ≤ 1 := by
      intro P hP
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hP
      exact halfspace_degree _ _
    have heq : {x : Plane | ∀ P ∈ F, eval x P ≤ 0} = E := by
      ext x
      change (∀ P ∈ F, eval x P ≤ 0) ↔
        ∀ i : GridIndex q, dot (gridPoint q i-p i) (x-p i) ≤ 0
      constructor
      · intro h i
        have hv := h _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
        simpa only [eval_halfspace] using hv
      · intro h P hP
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hP
        simpa only [eval_halfspace] using h i
    rw [← heq]
    exact finite_linear_format F hd
  have hcard : F.card ≤ 24*q+4 := by
    calc
      F.card ≤ (Finset.univ : Finset (GridIndex q)).card := Finset.card_image_le
      _ = 24*q+4 := by rw [Finset.card_univ]; exact gridIndex_card q
  obtain ⟨f,hf,hfc,hfd⟩ := hformat
  refine ⟨E,hcompact,hne.mono hsub,hconvex,hsub,⟨f,hf,hfc.trans (by omega),hfd⟩,?_⟩
  apply hausdorffDist_le_of_mem_dist (sq_nonneg δ)
  · exact hnear
  · intro z hz
    exact ⟨z,hsub hz,by simp only [dist_self]; exact sq_nonneg δ⟩

end DiscreteEntropy.Approximation.Polygon

namespace DiscreteEntropy.Approximation

theorem linear_polygon_entropy_upper (q : ℕ) (hq : 1 ≤ q) :
    ∃ E : Set Plane, IsCompact E ∧ E.Nonempty ∧ Convex ℝ E ∧ GMMCone.projection ⊆ E ∧
      HasFormat (24*q+5) 1 E ∧ hausdorffDist E GMMCone.projection ≤ ((q : ℝ)⁻¹)^2 := by
  apply Polygon.convex_square_polygon_upper GMMCone.projection GMMCone.isCompact_projection
    projection_nonempty GMMCone.convex_projection _ q hq
  intro z hz i
  have hb := GMMCone.box_bounds hz
  fin_cases i
  · exact ⟨hb.1,hb.2.1⟩
  · exact ⟨hb.2.2.1,hb.2.2.2⟩

end DiscreteEntropy.Approximation
