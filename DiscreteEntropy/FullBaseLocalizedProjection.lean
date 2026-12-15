/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.EntropyLocalizedTemplates
import DiscreteEntropy.GraphThickeningTransfer

/-! A stronger direct degree floor for unrestricted compact polynomial
sublevels in the actual fifteen-coordinate entropy space. -/
noncomputable section
open Set Metric MvPolynomial
namespace DiscreteEntropy.Approximation.Localized
open ProjectionBoundary

theorem frontier_budget_gap (B : ℕ) (hB : 2≤B)
    (F : Set (Fin 2 → ℝ)) (hF : IsCompact F) (hne : F.Nonempty)
    (Q : MvPolynomial (Fin 2) ℝ) (hQ : Q≠0) (hQD : Q.totalDegree+1≤B)
    (hz : ∀ z ∈ frontier F, eval z Q=0) :
    Real.exp (-Real.exp (cost (2*B^2)))≤hausdorffDist F GMMCone.fullProjection := by
  let D := max 1 Q.totalDegree
  have hD : 1≤D := le_max_left _ _
  have hDB : D+1≤B := by dsimp only [D]; omega
  have hgap := localized_full_atom_frontier_family_gap (I := Fin 1) 1 D hD (by simp)
    F hF hne (fun _ => Q) (fun _ => hQ) (fun _ => le_max_right _ _)
    (fun z hzF => ⟨0,hz z hzF⟩)
  have hrows : FactorialRate.rows 1 D≤2*B^2 := by
    simp only [FactorialRate.rows,Separated.count]
    norm_num
    gcongr
  exact (floor_antitone hrows).trans
    ((FactorialRate.double_exponential_floor 1 D hD).trans hgap)

def directRows (d : ℕ) : ℕ := 2*(projectionBudget 15 (d+6))^2
def directFloor (d : ℕ) : ℝ := Real.exp (-Real.exp (cost (directRows d)))/16

theorem directRows_eq (d : ℕ) : directRows d=2*(8*(d+7))^65536 := by
  norm_num [directRows,projectionBudget,← pow_mul,Nat.add_assoc]

theorem directFloor_pos (d : ℕ) : 0<directFloor d := by
  unfold directFloor
  positivity

/-- No convexity, outer-containment or nonempty-interior hypothesis is imposed
on the compact sublevel. The polynomial coefficients are arbitrary reals. -/
theorem full_base_direct_gap (d : ℕ) (P : MvPolynomial (Fin 15) ℝ)
    (hD : P.totalDegree ≤ d)
    (hE : IsCompact {w | eval w P ≤ 0})
    (hne : ({w | eval w P ≤ 0} : Set (Fin 15 → ℝ)).Nonempty) :
    directFloor d ≤ hausdorffDist {w | eval w P ≤ 0} GMMCone.fullNormalized := by
  let E := {w : Fin 15 → ℝ | eval w P ≤ 0}
  let H := hausdorffDist E GMMCone.fullNormalized
  let a := Real.exp (-Real.exp (cost (directRows d)))
  change a / 16 ≤ H
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr
  by_contra hn
  have hbad : 16 * H < a := by linarith
  let η := (a - 16 * H) / 34
  have hη : 0 < η := by dsimp only [η]; linarith
  have he : matrixImage Template.projectionCoefficients = GMMCone.project := by
    funext w
    exact Template.projectionCoefficients_apply w
  obtain ⟨F, hF, hFn, hclose, Q, hQ, hQD, hQz⟩ :=
    compact_sublevel_image_frontier_approximation Template.projectionCoefficients P hE hne
      16 (by norm_num) (fun w v => by rw [he]; exact Template.project_dist_bound w v) η hη
  rw [he] at hclose
  have hB : 2 ≤ projectionBudget 15 (d + 6) := by
    exact one_lt_pow' (by omega : 1 < 8 * (d + 6 + 1)) (by norm_num : 2 ^ 15 ≠ 0)
  have hbudget : projectionBudget 15 (P.totalDegree + 6) ≤ projectionBudget 15 (d + 6) :=
    Nat.pow_le_pow_left (by omega) _
  have hfloor : a ≤ hausdorffDist F GMMCone.fullProjection := by
    have hh := frontier_budget_gap (projectionBudget 15 (d + 6)) hB F hF hFn
      Q hQ (hQD.trans hbudget) hQz
    simpa only [a,directRows] using hh
  have hLc : IsCompact (GMMCone.project '' E) := hE.image GMMCone.continuous_project
  have hLn : (GMMCone.project '' E).Nonempty := hne.image _
  have htriangle : hausdorffDist F GMMCone.fullProjection ≤
      hausdorffDist F (GMMCone.project '' E) +
      hausdorffDist (GMMCone.project '' E) GMMCone.fullProjection :=
    hausdorffDist_triangle
      (hausdorffEDist_ne_top_of_nonempty_of_bounded hFn hLn hF.isBounded hLc.isBounded)
  have hproject := Template.project_hausdorff_bound E hE hne
  have htotal : a ≤ 17 * η + 16 * H := by
    dsimp only [H]
    norm_num only [show (16 : ℝ) + 1 = 17 by norm_num] at hclose
    exact hfloor.trans (htriangle.trans (add_le_add hclose hproject))
  dsimp only [η] at htotal
  linarith


theorem full_base_direct_explicit_gap (d : ℕ) (P : MvPolynomial (Fin 15) ℝ)
    (hD : P.totalDegree≤d) (hE : IsCompact {w | eval w P≤0})
    (hne : ({w | eval w P≤0} : Set (Fin 15 → ℝ)).Nonempty) :
    Real.exp (-Real.exp (cost (2*(8*(d+7))^65536)))/16≤
      hausdorffDist {w | eval w P≤0} GMMCone.fullNormalized := by
  simpa only [directFloor,directRows_eq] using full_base_direct_gap d P hD hE hne

theorem full_base_direct_complexity (d : ℕ) (P : MvPolynomial (Fin 15) ℝ)
    (hD : P.totalDegree≤d) (hE : IsCompact {w | eval w P≤0})
    (hne : ({w | eval w P≤0} : Set (Fin 15 → ℝ)).Nonempty)
    (ε : ℝ) (hε : 0<ε) (hsmall : 16*ε≤Real.exp (-1))
    (hclose : hausdorffDist {w | eval w P≤0} GMMCone.fullNormalized≤ε) :
    Real.log (Real.log (16*ε)⁻¹)≤cost (2*(8*(d+7))^65536) := by
  have hh := (full_base_direct_explicit_gap d P hD hE hne).trans hclose
  apply inverse_of_floor _ (16*ε) (by positivity) hsmall
  linarith only [hh]

end DiscreteEntropy.Approximation.Localized

