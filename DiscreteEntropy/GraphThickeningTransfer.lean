/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.GraphThickeningPolynomial
import DiscreteEntropy.IteratedProjectionBoundary
import Mathlib.Topology.MetricSpace.Thickening

/-! The degree-controlled frontier theorem applies to arbitrary compact
polynomial sublevels by thickening a literal linear graph. -/
noncomputable section
open Set Metric MvPolynomial
open scoped BigOperators
namespace DiscreteEntropy.ProjectionBoundary

theorem dropCoordinates_eq_ambientTail : dropCoordinates 2 15 = ambientTail := by
  funext v j
  fin_cases j <;> rfl

theorem graph_region_compact_closure (A : Fin 2 → Fin 15 → ℝ)
    (P : MvPolynomial (Fin 15) ℝ) (r δ : ℝ) (hδ : 0 < δ) :
    IsCompact (closure (strictRegion (graphAtoms A P r δ))) := by
  let K := {w : Fin 15 → ℝ | squareSum w ≤ r}
  have hK : IsCompact K := compact_squareSum_sublevel 15 r
  have hL : IsCompact (matrixImage A '' K) := hK.image (continuous_matrixImage A)
  have hb : Bornology.IsBounded (strictRegion (graphAtoms A P r δ)) :=
    ((hK.prod (hL.cthickening (r := δ))).image continuous_graphPack).isBounded.subset (by
      intro v hv
      obtain ⟨_, hquad, hdist⟩ := (graphAtoms_region A P r δ hδ v).mp hv
      refine ⟨(ambientHead v, ambientTail v), ⟨hquad.le, ?_⟩, graphPack_head_tail v⟩
      apply thickening_subset_cthickening δ _
      exact mem_thickening_iff.mpr
        ⟨matrixImage A (ambientHead v), ⟨ambientHead v, hquad.le, rfl⟩, hdist⟩)
  exact hb.isCompact_closure

/-- The plane image of a compact sublevel can be approximated arbitrarily
closely by compact sets whose frontier-polynomial degree has a fixed budget. -/
theorem compact_sublevel_image_frontier_approximation
    (A : Fin 2 → Fin 15 → ℝ) (P : MvPolynomial (Fin 15) ℝ)
    (hE : IsCompact {w | eval w P ≤ 0})
    (hne : ({w | eval w P ≤ 0} : Set (Fin 15 → ℝ)).Nonempty)
    (C : ℝ) (hC : 0 ≤ C)
    (hLip : ∀ w v, dist (matrixImage A w) (matrixImage A v) ≤ C * dist w v)
    (η : ℝ) (hη : 0 < η) :
    ∃ F : Set (Fin 2 → ℝ), IsCompact F ∧ F.Nonempty ∧
      hausdorffDist F (matrixImage A '' {w | eval w P ≤ 0}) ≤ (C + 1) * η ∧
      ∃ Q : MvPolynomial (Fin 2) ℝ, Q ≠ 0 ∧
        Q.totalDegree + 1 ≤ projectionBudget 15 (P.totalDegree + 6) ∧
        ∀ z ∈ frontier F, eval z Q = 0 := by
  classical
  obtain ⟨r, δ, _, hδ, hδη, _, _, hsub, hnear⟩ := exists_bounded_open_sublevel P hE hne η hη
  let O := strictRegion (graphAtoms A P r δ)
  let E := {w : Fin 15 → ℝ | eval w P ≤ 0}
  let L := matrixImage A '' E
  have hLE : IsCompact L := hE.image (continuous_matrixImage A)
  have hLn : L.Nonempty := hne.image _
  have hinclude : L ⊆ ambientTail '' O := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨graphPack w (matrixImage A w), ?_, ambientTail_pack _ _⟩
    apply (graphAtoms_region A P r δ hδ _).mpr
    simp only [ambientHead_pack, ambientTail_pack, dist_self]
    exact ⟨(hsub hw).1, (hsub hw).2, hδ⟩
  have hOn : O.Nonempty := by
    obtain ⟨z, hz⟩ := hLn
    obtain ⟨v, hv, _⟩ := hinclude hz
    exact ⟨v, hv⟩
  have hcompact := graph_region_compact_closure A P r δ hδ
  obtain ⟨hF, Q, hQ, hQD, hQz⟩ := exists_closed_projection_frontier_polynomial
    2 15 (P.totalDegree + 6) O (strictRegion_open _) hcompact
    (∏ i, graphAtoms A P r δ i) (strictRegion_product_ne_zero _ hOn)
    (graphAtoms_product_degree A P r δ) (fun x hx => strictRegion_frontier_zero _ hx)
  rw [dropCoordinates_eq_ambientTail] at hF hQz
  let F := closure (ambientTail '' O)
  have hLF : L ⊆ F := hinclude.trans subset_closure
  have hbound : ∀ z ∈ ambientTail '' O, infDist z L ≤ (C + 1) * η := by
    rintro z ⟨v, hv, rfl⟩
    obtain ⟨hp, hquad, hdist⟩ := (graphAtoms_region A P r δ hδ v).mp hv
    obtain ⟨w, hw, hclose⟩ := hnear (ambientHead v) ⟨hp, hquad⟩
    apply (infDist_le_dist_of_mem (show matrixImage A w ∈ L from ⟨w, hw, rfl⟩)).trans
    calc
      dist (ambientTail v) (matrixImage A w) ≤
          dist (ambientTail v) (matrixImage A (ambientHead v)) +
          dist (matrixImage A (ambientHead v)) (matrixImage A w) := dist_triangle _ _ _
      _ ≤ δ + C * η := add_le_add hdist.le
        ((hLip _ _).trans (mul_le_mul_of_nonneg_left hclose.le hC))
      _ ≤ (C + 1) * η := by nlinarith only [hδη]
  have hclosedBound : F ⊆ {z | infDist z L ≤ (C + 1) * η} :=
    closure_minimal (fun z hz => hbound z hz)
      (isClosed_le (continuous_infDist_pt L) continuous_const)
  refine ⟨F, hF, hLn.mono hLF, ?_, Q, hQ, hQD, hQz⟩
  apply hausdorffDist_le_of_mem_dist (by positivity)
  · intro z hz
    obtain ⟨w, hw, he⟩ := hLE.exists_infDist_eq_dist hLn z
    exact ⟨w, hw, he ▸ hclosedBound hz⟩
  · intro z hz
    exact ⟨z, hLF hz, by simp only [dist_self]; positivity⟩

end DiscreteEntropy.ProjectionBoundary
