/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.PiecewiseRational
import Mathlib.Data.Sign.Basic

/-! Every sign test on a finitely piecewise rational parameter function
is already a finite Boolean polynomial sign condition. -/
namespace SPLP.RealElimination
noncomputable section
open Set MvPolynomial
open scoped Classical
variable {ι : Type*} {C : PolynomialSignDomain ι} {f g : (ι → ℝ) → ℝ}

namespace PiecewiseRational

theorem zero_set (hf : PiecewiseRational C f) : C.holds {x | f x = 0} := by
  obtain ⟨I, hI, S, p, q, hS, coverS, hF⟩ := hf
  letI := hI
  have h := C.iUnion (fun i => S i ∩ {x | eval x (p i) = 0})
    (fun i => C.inter (hS i) (C.zero (p i)))
  have heq : {x | f x = 0} = ⋃ i, S i ∩ {x | eval x (p i) = 0} := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := coverS x
      obtain ⟨hq, hfi⟩ := hF i x hi
      refine ⟨i, hi, ?_⟩
      simpa only [hfi, div_eq_zero_iff, or_false, hq] using hx
    · rintro ⟨i, hi, hp⟩
      rw [(hF i x hi).2, hp, zero_div]
  exact heq.symm ▸ h

theorem positive_set (hf : PiecewiseRational C f) : C.holds {x | 0 < f x} := by
  obtain ⟨I, hI, S, p, q, hS, coverS, hF⟩ := hf
  letI := hI
  have h := C.iUnion (fun i => S i ∩ {x | 0 < eval x (p i * q i)})
    (fun i => C.inter (hS i) (C.positive (p i * q i)))
  have heq : {x | 0 < f x} = ⋃ i, S i ∩ {x | 0 < eval x (p i * q i)} := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := coverS x
      refine ⟨i, hi, ?_⟩
      simpa only [(hF i x hi).2, eval_mul, div_pos_iff, mul_pos_iff] using hx
    · rintro ⟨i, hi, hp⟩
      simpa only [(hF i x hi).2, eval_mul, div_pos_iff, mul_pos_iff] using hp
  exact heq.symm ▸ h

theorem negative_set (hf : PiecewiseRational C f) : C.holds {x | f x < 0} := by
  simpa only [Left.neg_pos_iff] using hf.neg.positive_set

theorem nonzero_set (hf : PiecewiseRational C f) : C.holds {x | f x ≠ 0} := C.compl hf.zero_set

theorem eq_set (hf : PiecewiseRational C f) (hg : PiecewiseRational C g) :
    C.holds {x | f x = g x} := by
  simpa only [sub_eq_zero] using (hf.sub hg).zero_set

theorem lt_set (hf : PiecewiseRational C f) (hg : PiecewiseRational C g) :
    C.holds {x | f x < g x} := by
  simpa only [sub_pos] using (hg.sub hf).positive_set

theorem le_set (hf : PiecewiseRational C f) (hg : PiecewiseRational C g) :
    C.holds {x | f x ≤ g x} := by
  simpa only [compl_setOf, not_lt] using C.compl (hg.lt_set hf)

theorem abs (hf : PiecewiseRational C f) : PiecewiseRational C (fun x => |f x|) := by
  have h := PiecewiseRational.ite {x | 0 ≤ f x} ((const C 0).le_set hf) hf hf.neg
  apply h.congr
  intro x
  change (if 0 ≤ f x then f x else -f x) = |f x|
  split_ifs with hx
  · exact (abs_of_nonneg hx).symm
  · exact (abs_of_neg (lt_of_not_ge hx)).symm

theorem max (hf : PiecewiseRational C f) (hg : PiecewiseRational C g) :
    PiecewiseRational C (fun x => max (f x) (g x)) := by
  have h := PiecewiseRational.ite {x | f x ≤ g x} (hf.le_set hg) hg hf
  apply h.congr
  intro x
  change (if f x ≤ g x then g x else f x) = Max.max (f x) (g x)
  split_ifs with hx
  · exact (max_eq_right hx).symm
  · exact (max_eq_left (le_of_not_ge hx)).symm

theorem min (hf : PiecewiseRational C f) (hg : PiecewiseRational C g) :
    PiecewiseRational C (fun x => min (f x) (g x)) := by
  have h := PiecewiseRational.ite {x | f x ≤ g x} (hf.le_set hg) hf hg
  apply h.congr
  intro x
  change (if f x ≤ g x then f x else g x) = Min.min (f x) (g x)
  split_ifs with hx
  · exact (min_eq_left hx).symm
  · exact (min_eq_right (le_of_not_ge hx)).symm

theorem sign_set (hf : PiecewiseRational C f) (s : SignType) :
    C.holds {x | SignType.sign (f x) = s} := by
  cases s with
  | zero => simpa only [SignType.zero_eq_zero, sign_eq_zero_iff] using hf.zero_set
  | pos => simpa only [SignType.pos_eq_one, sign_eq_one_iff] using hf.positive_set
  | neg => simpa only [SignType.neg_eq_neg_one, sign_eq_neg_one_iff] using hf.negative_set

/-- Arbitrary predicates on finitely many rational-function signs are
finite unions of simultaneous sign fibers. This is a proof, not an
enumeration of the sign patterns. -/
theorem sign_condition {κ : Type*} [Finite κ] (a : κ → (ι → ℝ) → ℝ)
    (ha : ∀ i, PiecewiseRational C (a i)) (Φ : (κ → SignType) → Prop) :
    C.holds {x | Φ (fun i => SignType.sign (a i x))} := by
  classical
  let A : (κ → SignType) → Set (ι → ℝ) :=
    fun s => if Φ s then ⋂ i, {x | SignType.sign (a i x) = s i} else ∅
  have hA : ∀ s, C.holds (A s) := by
    intro s
    dsimp [A]
    split_ifs
    · exact C.iInter _ (fun i => (ha i).sign_set (s i))
    · exact C.empty
  have heq : {x | Φ (fun i => SignType.sign (a i x))} = ⋃ s, A s := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · intro hx
      refine ⟨fun i => SignType.sign (a i x), ?_⟩
      simp [A, hx]
    · rintro ⟨s, hs⟩
      by_cases hΦ : Φ s
      · have hsign : ∀ i, SignType.sign (a i x) = s i := by simpa [A, hΦ] using hs
        rwa [funext hsign]
      · simp [A, hΦ] at hs
  exact heq.symm ▸ C.iUnion A hA

end PiecewiseRational
end
end SPLP.RealElimination
