/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace SPLP.RealElimination
noncomputable section
open Polynomial
open scoped Classical

def divisionStep (p q : ℝ[X]) : ℝ[X] :=
  p - q * (C p.leadingCoeff * X ^ (p.natDegree - q.natDegree))

/-- Fixed-depth long division by a monic polynomial. The zero-fuel value is
the current numerator; sufficient fuel will be proved from its degree. -/
def monicRemainderFuel : ℕ → ℝ[X] → ℝ[X] → ℝ[X]
  | 0, p, _ => p
  | n + 1, p, q =>
      if p ≠ 0 ∧ q.natDegree ≤ p.natDegree then
        monicRemainderFuel n (divisionStep p q) q else p

@[simp] theorem monicRemainderFuel_zero (n : ℕ) (q : ℝ[X]) :
    monicRemainderFuel n 0 q = 0 := by
  cases n <;> simp [monicRemainderFuel]

theorem divisionStep_mod (p q : ℝ[X]) : (divisionStep p q) % q = p % q := by
  apply Polynomial.mod_eq_of_dvd_sub
  refine ⟨-(C p.leadingCoeff * X ^ (p.natDegree - q.natDegree)), ?_⟩
  dsimp [divisionStep]
  ring

/-- Degree descent proves equality to the actual polynomial remainder,
with no division algorithm or correctness oracle as a premise. -/
theorem monicRemainderFuel_eq (n : ℕ) (p q : ℝ[X]) (hq : q.Monic)
    (hn : p.natDegree < n) : monicRemainderFuel n p q = p % q := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    by_cases hp : p = 0
    · subst p
      simp
    by_cases hqp : q.natDegree ≤ p.natDegree
    · rw [monicRemainderFuel, if_pos ⟨hp, hqp⟩]
      let r := divisionStep p q
      change monicRemainderFuel n r q = p % q
      have hd : r.degree < p.degree := by
        apply div_wf_lemma _ hq
        refine ⟨?_, hp⟩
        rw [degree_eq_natDegree hq.ne_zero, degree_eq_natDegree hp]
        exact_mod_cast hqp
      have hm : r % q = p % q := divisionStep_mod p q
      by_cases hr : r = 0
      · rw [hr, monicRemainderFuel_zero]
        simpa only [hr, EuclideanDomain.zero_mod] using hm
      · rw [ih r ((natDegree_lt_natDegree hr hd).trans_le (Nat.lt_succ_iff.mp hn))]
        exact hm
    · rw [monicRemainderFuel, if_neg (fun h => hqp h.2)]
      exact ((mod_eq_self_iff hq.ne_zero).mpr (degree_lt_degree (lt_of_not_ge hqp))).symm

/-- Real remainder after one coefficient normalization and a fixed number
of subtraction steps. The zero divisor is handled explicitly. -/
theorem remainder_eq_normalized_fuel (D : ℕ) (p q : ℝ[X]) (hp : p.natDegree ≤ D) :
    p % q = if q = 0 then p else
      monicRemainderFuel (D + 1) p (q * C q.leadingCoeff⁻¹) := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [if_neg hq, monicRemainderFuel_eq _ _ _ (monic_mul_leadingCoeff_inv hq)
      (Nat.lt_succ_of_le hp)]
    rw [← modByMonic_eq_mod _ (monic_mul_leadingCoeff_inv hq), ← mod_def]

end
end SPLP.RealElimination
