/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.PolynomialTailPatterns

/-! A fixed finite-depth remainder sequence for the parameter argument. -/
namespace SPLP.RealElimination
noncomputable section
open Polynomial
open scoped Classical

def sturmSeqFuel : ℕ → ℝ[X] → ℝ[X] → List ℝ[X]
  | 0, _, _ => []
  | n + 1, p, q => if p = 0 then [] else p :: sturmSeqFuel n q (-p % q)

@[simp] theorem sturmSeqFuel_zero (n : ℕ) (q : ℝ[X]) : sturmSeqFuel n 0 q = [] := by
  cases n <;> simp [sturmSeqFuel]

/-- The degree bound controls the whole sequence, including a zero or
constant divisor. No iteration until numerical convergence is required. -/
theorem sturmSeqFuel_eq (n : ℕ) (p q : ℝ[X])
    (hn : (if q = 0 then 1 else q.natDegree + 2) ≤ n) :
    sturmSeqFuel n p q = Sturm.sturmSeq p q := by
  induction n generalizing p q with
  | zero => split_ifs at hn <;> omega
  | succ n ih =>
    by_cases hp : p = 0
    · subst p
      simp
    by_cases hq : q = 0
    · subst q
      simp [sturmSeqFuel, hp]
    have hr : (if -p % q = 0 then 1 else (-p % q).natDegree + 2) ≤ n := by
      rw [if_neg hq] at hn
      split_ifs with hz
      · omega
      · have hd : (-p % q).natDegree < q.natDegree :=
          natDegree_lt_natDegree hz (degree_mod_lt (-p) hq)
        omega
    rw [sturmSeqFuel, if_neg hp, ih q (-p % q) hr]
    conv_rhs => rw [Sturm.sturmSeq, if_neg hp]

theorem sturmSeqFuel_eq_of_degree_le {D : ℕ} (p q : ℝ[X]) (hq : q.natDegree ≤ D) :
    sturmSeqFuel (D + 2) p q = Sturm.sturmSeq p q := by
  apply sturmSeqFuel_eq
  split_ifs <;> omega

theorem tarskiQuery_eq_fuel {D : ℕ} (H Q : ℝ[X])
    (hD : (H.derivative * Q).natDegree ≤ D) :
    tarskiQuery H Q = (Sturm.seqVarR (sturmSeqFuel (D + 2) H (H.derivative * Q)) : ℚ) := by
  rw [sturmSeqFuel_eq_of_degree_le H _ hD, tarskiQuery_eq_remainder_variation]
  rfl

/-- A root-bound-free, fixed-depth coefficient criterion. The displayed
degree bound is the only premise needed to replace the well-founded
Sturm recurrence by a uniformly finite calculation. -/
theorem exists_sign_condition_iff_tails_fuel {ι : Type*} [Fintype ι]
    (p : ι → ℝ[X]) (Φ : (ι → SignType) → Prop) (D : ℕ)
    (hD : ∀ e : ι → Fin 3,
      ((criticalPolynomial (familyProduct p)).derivative * exponentPolynomial p e).natDegree ≤ D) :
    (∃ x : ℝ, Φ (fun i => SignType.sign ((p i).eval x))) ↔
      Φ (fun i => positiveTail (p i)) ∨ Φ (fun i => negativeTail (p i)) ∨
      ∃ σ : ι → SignType, Φ σ ∧
        0 < ∑ e : ι → Fin 3, (∏ i, selectorCoeff (σ i) (e i)) *
          (Sturm.seqVarR (sturmSeqFuel (D + 2) (criticalPolynomial (familyProduct p))
            ((criticalPolynomial (familyProduct p)).derivative * exponentPolynomial p e)) : ℚ) := by
  rw [exists_sign_condition_iff_tails_roots]
  apply or_congr_right
  apply or_congr_right
  have hH := criticalPolynomial_ne_zero (familyProduct_ne_zero p)
  have he (σ : ι → SignType) := exists_root_pattern_iff_query_positive hH p σ
  simp_rw [tarskiQuery_eq_fuel _ _ (hD _)] at he
  constructor
  · rintro ⟨x, hx, hΦ⟩
    refine ⟨fun i => SignType.sign ((p i).eval x), hΦ, ?_⟩
    exact (he _).mp ⟨x, hx, fun _ => rfl⟩
  · rintro ⟨σ, hΦ, hpos⟩
    obtain ⟨x, hx, hsign⟩ := (he σ).mpr hpos
    exact ⟨x, hx, (congrArg Φ (funext hsign)).mpr hΦ⟩

end
end SPLP.RealElimination
