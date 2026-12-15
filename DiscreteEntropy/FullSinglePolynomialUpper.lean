/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.SinglePolynomialUpper
import DiscreteEntropy.FullEntropyProjection

/-! A single polynomial approximates the full normalized entropy projection,
including its negative-deficit part. The degree cost is explicit. -/
noncomputable section
set_option maxHeartbeats 1000000
open scoped BigOperators Classical
open Set Metric MvPolynomial
namespace DiscreteEntropy.Approximation.Chebyshev

theorem linear_substitution_degree (f : Fin 2 → MvPolynomial (Fin 2) ℝ)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (P : MvPolynomial (Fin 2) ℝ) :
    (bind₁ f P).totalDegree ≤ P.totalDegree := by
  have he : bind₁ f P=∑ d ∈ P.support, bind₁ f (monomial d (P.coeff d)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [he]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [bind₁_monomial]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  calc
    _ ≤ ∑ i ∈ d.support, (f i^d i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ d.support, d i := by
      apply Finset.sum_le_sum
      intro i _
      exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hf i))
    _ ≤ P.totalDegree := le_totalDegree hd

def scalePoly (c : ℝ) (P : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  bind₁ (fun i => C c*X i) P

theorem eval_scalePoly (c : ℝ) (P : MvPolynomial (Fin 2) ℝ) (x : Plane) :
    eval x (scalePoly c P)=eval (c • x) P := by
  change eval₂Hom (RingHom.id ℝ) x (bind₁ _ P)=_
  rw [eval₂Hom_bind₁]
  simp only [map_mul,eval₂Hom_C,eval₂Hom_X',RingHom.id_apply]
  rfl

theorem scalePoly_degree (c : ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    (scalePoly c P).totalDegree ≤ P.totalDegree :=
  linear_substitution_degree _ (fun i => (totalDegree_mul _ _).trans (by simp)) P

theorem full_projection_norm {z : Plane} (hz : z ∈ GMMCone.fullProjection) : ‖z‖ ≤ 3 := by
  obtain ⟨h,hh,rfl⟩ := hz
  have he0 := GMMCone.error_nonneg hh.1
  have he1 := GMMCone.error_le_total hh.1
  have hd1 := (GMMCone.deficit_le_principal hh.1).trans (GMMCone.principal_bounds hh.1).2
  have hM := (GMMCone.principal_bounds hh.1).1
  have ha := (GMMCone.cmi_bounds hh.1 {0} {1} {2}).2
  have hb := (GMMCone.cmi_bounds hh.1 {0} {1} {3}).2
  have hc := (GMMCone.cmi_bounds hh.1 {2} {3} ∅).2
  rw [GMMCone.cmi_empty] at hc
  have hd0 : -3 ≤ deficit h := by
    simp only [deficit,GMMCone.principal,_root_.sub_apply] at *
    rw [hh.2] at ha hb hc
    linarith only [ha,hb,hc,hM]
  rw [hh.2] at he1 hd1
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · change |GMMCone.error h/4| ≤ 3
    rw [abs_of_nonneg (by positivity)]
    linarith only [he1]
  · change |deficit h| ≤ 3
    exact abs_le.mpr ⟨hd0,hd1.trans (by norm_num)⟩

/-- The full actual target, with one polynomial of degree at most
64 q (floor(log₂(24q+4))+1) and maximum-norm error at most 3/q². -/
theorem full_single_polynomial_entropy_upper (q : ℕ) (hq : 1 ≤ q) :
    ∃ P : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ degreeBudget q ∧
      IsCompact {x : Plane | eval x P ≤ 0} ∧ {x : Plane | eval x P ≤ 0}.Nonempty ∧
      GMMCone.fullProjection ⊆ {x : Plane | eval x P ≤ 0} ∧
      hausdorffDist {x : Plane | eval x P ≤ 0} GMMCone.fullProjection ≤ 3*((q : ℝ)⁻¹)^2 := by
  let S : Set Plane := (fun z : Plane => (1/3 : ℝ) • z) '' GMMCone.fullProjection
  have hS : IsCompact S := GMMCone.isCompact_fullProjection.image (by fun_prop)
  have hne : S.Nonempty := GMMCone.fullProjection_nonempty.image _
  have hc : Convex ℝ S := by
    exact GMMCone.convex_fullProjection.linear_image ((1/3 : ℝ) • (LinearMap.id : Plane →ₗ[ℝ] Plane))
  have hn : ∀ z ∈ S, ‖z‖ ≤ 1 := by
    rintro z ⟨w,hw,rfl⟩
    have hb := full_projection_norm hw
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 1/3)]
    linarith only [hb]
  obtain ⟨P,hdeg,hcompact,hpn,hsub,hclose⟩ := convex_plane_single_polynomial S hS hne hc hn q hq
  let Q := scalePoly (1/3) P
  let E : Set Plane := {x | eval x Q ≤ 0}
  have hE : E=(fun z : Plane => (3 : ℝ) • z) '' {x : Plane | eval x P ≤ 0} := by
    ext x
    constructor
    · intro hx
      refine ⟨(1/3 : ℝ) • x,?_,?_⟩
      · simpa only [E,Q,mem_setOf_eq,eval_scalePoly] using hx
      · simp [smul_smul]
    · rintro ⟨z,hz,rfl⟩
      simpa [E,Q,eval_scalePoly,smul_smul] using hz
  have hsubQ : GMMCone.fullProjection ⊆ E := by
    intro z hz
    have hh := hsub ⟨z,hz,rfl⟩
    simpa only [E,Q,mem_setOf_eq,eval_scalePoly] using hh
  have hcompactQ : IsCompact E := by rw [hE]; exact hcompact.image (by fun_prop)
  refine ⟨Q,(scalePoly_degree _ P).trans hdeg,hcompactQ,
    GMMCone.fullProjection_nonempty.mono hsubQ,hsubQ,?_⟩
  apply hausdorffDist_le_of_mem_dist (by positivity)
  · intro x hx
    have hxP : (1/3 : ℝ) • x ∈ {z : Plane | eval z P ≤ 0} := by
      simpa only [E,Q,mem_setOf_eq,eval_scalePoly] using hx
    obtain ⟨z,hz,heq⟩ := hS.exists_infDist_eq_dist hne ((1/3 : ℝ) • x)
    have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded hpn hne hcompact.isBounded hS.isBounded
    have hd := (infDist_le_hausdorffDist_of_mem hxP hfin).trans hclose
    rw [heq] at hd
    obtain ⟨w,hw,rfl⟩ := hz
    refine ⟨w,hw,?_⟩
    have he : dist ((1/3 : ℝ) • x) ((1/3 : ℝ) • w)=(1/3 : ℝ)*dist x w := by
      rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs]
      norm_num [dist_eq_norm]
    rw [he] at hd
    linarith only [hd]
  · intro z hz
    exact ⟨z,hsubQ hz,by simp only [dist_self]; positivity⟩

theorem full_one_atom_entropy_upper (q : ℕ) (hq : 1 ≤ q) :
    ∃ E : Set Plane, IsCompact E ∧ E.Nonempty ∧ GMMCone.fullProjection ⊆ E ∧
      HasFormat 1 (degreeBudget q) E ∧
      hausdorffDist E GMMCone.fullProjection ≤ 3*((q : ℝ)⁻¹)^2 := by
  obtain ⟨P,hdeg,hc,hn,hs,hd⟩ := full_single_polynomial_entropy_upper q hq
  exact ⟨_,hc,hn,hs,one_atom_format P _ hdeg,hd⟩

end DiscreteEntropy.Approximation.Chebyshev
