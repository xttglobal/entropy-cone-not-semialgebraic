/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! An explicit finite-Boolean interface for parameter sign proofs.
No projection, quantifier closure or countable union is assumed. -/
namespace SPLP.RealElimination
open Set MvPolynomial

structure PolynomialSignDomain (ι : Type*) where
  holds : Set (ι → ℝ) → Prop
  univ : holds Set.univ
  inter {S T} : holds S → holds T → holds (S ∩ T)
  compl {S} : holds S → holds Sᶜ
  zero (p : MvPolynomial ι ℝ) : holds {x | eval x p = 0}
  positive (p : MvPolynomial ι ℝ) : holds {x | 0 < eval x p}

namespace PolynomialSignDomain
variable {ι : Type*} (C : PolynomialSignDomain ι)

theorem empty : C.holds (∅ : Set (ι → ℝ)) := by
  simpa using C.compl C.univ

theorem union {S T : Set (ι → ℝ)} (hS : C.holds S) (hT : C.holds T) :
    C.holds (S ∪ T) := by
  simpa only [compl_inter, compl_compl] using C.compl (C.inter (C.compl hS) (C.compl hT))

theorem biUnion {κ : Type*} (s : Finset κ) (A : κ → Set (ι → ℝ))
    (hA : ∀ i ∈ s, C.holds (A i)) : C.holds (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using C.empty
  | @insert i s hi ih =>
    simpa using C.union (hA i (by simp)) (ih (fun j hj => hA j (by simp [hj])))

theorem iUnion {κ : Type*} [Finite κ] (A : κ → Set (ι → ℝ))
    (hA : ∀ i, C.holds (A i)) : C.holds (⋃ i, A i) := by
  classical
  letI := Fintype.ofFinite κ
  simpa using C.biUnion Finset.univ A (fun i _ => hA i)

theorem iInter {κ : Type*} [Finite κ] (A : κ → Set (ι → ℝ))
    (hA : ∀ i, C.holds (A i)) : C.holds (⋂ i, A i) := by
  simpa only [compl_iUnion, compl_compl] using C.compl (C.iUnion (fun i => (A i)ᶜ)
    (fun i => C.compl (hA i)))

theorem nonzero (p : MvPolynomial ι ℝ) : C.holds {x | eval x p ≠ 0} := C.compl (C.zero p)

end PolynomialSignDomain
end SPLP.RealElimination
