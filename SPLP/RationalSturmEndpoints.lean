/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RationalPolynomialRemainder
import SPLP.RationalVariationScan

namespace SPLP.RealElimination
noncomputable section
open Set Polynomial
open scoped Classical
variable {ι : Type*} {C : PolynomialSignDomain ι}

theorem PiecewiseRational.sturmSign {f : (ι → ℝ) → ℝ} (hf : PiecewiseRational C f) :
    PiecewiseRational C (fun x => (Sturm.sgn (f x) : ℝ)) := by
  have hz := PiecewiseRational.ite {x | f x = 0} hf.zero_set
    (PiecewiseRational.const C 0) (PiecewiseRational.const C (-1))
  have h := PiecewiseRational.ite {x | 0 < f x} hf.positive_set (PiecewiseRational.const C 1) hz
  apply h.congr
  intro x
  by_cases hp : 0 < f x <;> by_cases h0 : f x = 0 <;> simp [Sturm.sgn, hp, h0]

theorem RationalPolynomial.positiveInfinity {p : (ι → ℝ) → ℝ[X]} (hp : RationalPolynomial C p) :
    PiecewiseRational C (fun x => (Sturm.sgn_pos_inf (p x) : ℝ)) := hp.leadingCoeff.sturmSign

theorem RationalPolynomial.negativeInfinity {p : (ι → ℝ) → ℝ[X]} (hp : RationalPolynomial C p) :
    PiecewiseRational C (fun x => (Sturm.sgn_neg_inf (p x) : ℝ)) := by
  obtain ⟨D, hD⟩ := hp.bounded
  let a : (ι → ℝ) → Fin (D + 1) := fun x => ⟨(p x).natDegree, Nat.lt_succ_of_le (hD x)⟩
  have ha : ∀ i, C.holds {x | a x = i} := by
    intro i
    simpa only [a, Fin.ext_iff] using hp.degree_eq_set i.val
  have hpar := PiecewiseRational.select a ha
    (fun i _ => if Even i.val then (1 : ℝ) else -1)
    (fun i => PiecewiseRational.const C (if Even i.val then 1 else -1))
  apply (hpar.mul hp.positiveInfinity).congr
  intro x
  by_cases hx : Even (p x).natDegree <;>
    simp [a, Sturm.sgn_pos_inf, Sturm.sgn_neg_inf, hx]

theorem positiveInfinity_list_map (l : List ℝ[X]) :
    Sturm.seq_sgn_pos_inf l = l.map (fun p => (Sturm.sgn_pos_inf p : ℝ)) := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [Sturm.seq_sgn_pos_inf, List.map_cons, ih]

theorem negativeInfinity_list_map (l : List ℝ[X]) :
    Sturm.seq_sgn_neg_inf l = l.map (fun p => (Sturm.sgn_neg_inf p : ℝ)) := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [Sturm.seq_sgn_neg_inf, List.map_cons, ih]

theorem rational_seqVarR {l : (ι → ℝ) → List ℝ[X]}
    (hl : FiniteListFamily C (RationalPolynomial C) l) :
    PiecewiseRational C (fun x => (Sturm.seqVarR (l x) : ℝ)) := by
  have hpos := hl.map (fun _ p => (Sturm.sgn_pos_inf p : ℝ)) (fun _ hp => hp.positiveInfinity)
  have hneg := hl.map (fun _ p => (Sturm.sgn_neg_inf p : ℝ)) (fun _ hp => hp.negativeInfinity)
  simpa only [Sturm.seqVarR, positiveInfinity_list_map, negativeInfinity_list_map,
    Int.cast_sub, Int.cast_natCast] using (rational_seqVar hneg).sub (rational_seqVar hpos)

end
end SPLP.RealElimination
