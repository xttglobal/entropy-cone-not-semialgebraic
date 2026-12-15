/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.PolynomialCoordinateProjection
import Entropy.SemialgebraicProjectionApplications

namespace Entropy
noncomputable section
open Set

/-- The target is the literal finite-Boolean definition, with arbitrary real
coefficients. No existential closure is included in this domain. -/
def semialgebraicSignDomain (ι : Type*) : SPLP.RealElimination.PolynomialSignDomain ι where
  holds := IsSemialgebraic
  univ := isSemialgebraic_univ
  inter := IsSemialgebraic.inter
  compl := IsSemialgebraic.compl
  zero := IsSemialgebraic.zero
  positive := IsSemialgebraic.positive

theorem IsSemialgebraic.sign_representation {ι : Type*} {S : Set (ι → ℝ)}
    (hS : IsSemialgebraic S) : SPLP.RealElimination.HasSignRepresentation S := by
  induction hS with
  | positive p => exact .positive p
  | zero p => exact .zero p
  | union _ _ hs ht => exact hs.union ht
  | inter _ _ hs ht => exact hs.inter ht
  | compl _ hs => exact hs.compl

/-- Tarski--Seidenberg for the original finite-Boolean polynomial predicate. -/
theorem semialgebraicProjection : SemialgebraicProjection := by
  apply semialgebraicProjection_of_one_coordinate
  intro n S hS
  exact SPLP.RealElimination.signRepresentation_project (semialgebraicSignDomain (Fin n))
    hS.sign_representation

theorem IsSemialgebraic.polynomial_image {n m : ℕ} {S : Set (Fin m → ℝ)}
    (hS : IsSemialgebraic S) (p : Fin n → MvPolynomial (Fin m) ℝ) :
    IsSemialgebraic ((fun z i => MvPolynomial.eval z (p i)) '' S) :=
  hS.polynomial_image_of_projection semialgebraicProjection p

theorem IsSpectrahedralShadow.semialgebraic {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsSpectrahedralShadow S) : IsSemialgebraic S :=
  hS.semialgebraic_of_projection semialgebraicProjection

end
end Entropy
