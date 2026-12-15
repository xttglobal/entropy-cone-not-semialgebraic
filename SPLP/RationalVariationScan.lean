/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteListFamilies
import SPLP.SturmTarski.SturmSeq

namespace SPLP.RealElimination
noncomputable section
open Set
open scoped Classical

/-- Scan a finite real list while retaining the last nonzero sign. A
zero initial value gives the ordinary number of sign changes. -/
def changesAfter (a : ℝ) : List ℝ → ℕ
  | [] => 0
  | b :: l => if b = 0 then changesAfter a l else
      (if a * b < 0 then 1 else 0) + changesAfter b l

theorem changesAfter_eq (a : ℝ) (l : List ℝ) :
    changesAfter a l = Sturm.seqVar (a :: l) := by
  induction l generalizing a with
  | nil => simp [changesAfter, Sturm.seqVar]
  | cons b l ih =>
    by_cases hb : b = 0
    · simp [changesAfter, Sturm.seqVar, hb, ih]
    · by_cases hab : a * b < 0
      · simp [changesAfter, Sturm.seqVar, hb, hab, ih]
      · simp [changesAfter, Sturm.seqVar, hb, hab, ih]

theorem seqVar_zero_cons (l : List ℝ) : Sturm.seqVar (0 :: l) = Sturm.seqVar l := by
  cases l with
  | nil => simp [Sturm.seqVar]
  | cons b l =>
    by_cases hb : b = 0
    · subst b
      simp [Sturm.seqVar]
    · simp [Sturm.seqVar, hb]

theorem changesAfter_zero (l : List ℝ) : changesAfter 0 l = Sturm.seqVar l :=
  (changesAfter_eq 0 l).trans (seqVar_zero_cons l)

variable {ι : Type*} {C : PolynomialSignDomain ι} {l : (ι → ℝ) → List ℝ}

theorem rational_changesAfter (hl : FiniteListFamily C (PiecewiseRational C) l)
    (a : (ι → ℝ) → ℝ) (ha : PiecewiseRational C a) :
    PiecewiseRational C (fun x => (changesAfter (a x) (l x) : ℝ)) := by
  induction hl generalizing a with
  | nil => simpa only [changesAfter, Nat.cast_zero] using PiecewiseRational.const C 0
  | @cons b l hb hl ih =>
    have hind := PiecewiseRational.ite {x | a x * b x < 0} (ha.mul hb).negative_set
      (PiecewiseRational.const C 1) (PiecewiseRational.const C 0)
    have h := PiecewiseRational.ite {x | b x = 0} hb.zero_set
      (ih a ha) (hind.add (ih b hb))
    apply h.congr
    intro x
    by_cases hb0 : b x = 0 <;> by_cases hab : a x * b x < 0 <;>
      simp [changesAfter, hb0, hab]
  | branch S hS hl hr ihl ihr =>
    have h := PiecewiseRational.ite S hS (ihl a ha) (ihr a ha)
    apply h.congr
    intro x
    by_cases hx : x ∈ S
    · simp only [if_pos hx]
    · simp only [if_neg hx]

theorem rational_seqVar (hl : FiniteListFamily C (PiecewiseRational C) l) :
    PiecewiseRational C (fun x => (Sturm.seqVar (l x) : ℝ)) := by
  simpa only [changesAfter_zero] using rational_changesAfter hl (fun _ => 0) (PiecewiseRational.const C 0)

end
end SPLP.RealElimination
