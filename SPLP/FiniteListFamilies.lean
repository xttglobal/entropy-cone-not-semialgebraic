/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RationalSignFunctions

namespace SPLP.RealElimination
noncomputable section
open Set
open scoped Classical
variable {ι α β : Type*}

/-- Lists built by finitely many cons operations and finite-Boolean
parameter branches. Length may depend on the parameters. -/
inductive FiniteListFamily (C : PolynomialSignDomain ι)
    (P : ((ι → ℝ) → α) → Prop) : ((ι → ℝ) → List α) → Prop
  | nil : FiniteListFamily C P (fun _ => [])
  | cons {a l} : P a → FiniteListFamily C P l →
      FiniteListFamily C P (fun x => a x :: l x)
  | branch (S : Set (ι → ℝ)) (hS : C.holds S) {l r} :
      FiniteListFamily C P l → FiniteListFamily C P r →
      FiniteListFamily C P (fun x => if x ∈ S then l x else r x)

namespace FiniteListFamily
variable {C : PolynomialSignDomain ι} {P : ((ι → ℝ) → α) → Prop}
  {Q : ((ι → ℝ) → β) → Prop} {l r : (ι → ℝ) → List α}

theorem congr (hl : FiniteListFamily C P l) (he : ∀ x, l x = r x) :
    FiniteListFamily C P r := funext he ▸ hl

theorem map (hl : FiniteListFamily C P l) (f : (ι → ℝ) → α → β)
    (hf : ∀ a, P a → Q (fun x => f x (a x))) :
    FiniteListFamily C Q (fun x => (l x).map (f x)) := by
  induction hl with
  | nil => exact .nil
  | cons ha hl ih => exact .cons (hf _ ha) ih
  | branch S hS hl hr ihl ihr =>
    apply (FiniteListFamily.branch S hS ihl ihr).congr
    intro x
    by_cases hx : x ∈ S
    · simp only [if_pos hx]
    · simp only [if_neg hx]

end FiniteListFamily
end
end SPLP.RealElimination
