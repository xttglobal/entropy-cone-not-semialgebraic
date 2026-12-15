/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.QECostElimination

/-! Explicit one-variable elimination cost directly from the input syntax. -/
namespace DiscreteEntropy.Template.QECost
open Entropy

def specializationSize (B : ℕ) : ℕ := (8*(B+1))^B
def eliminationStep (B : ℕ) : ℕ := eliminationSize B B (specializationSize B)

theorem specializationSize_pos (B : ℕ) : 0 < specializationSize B := by
  unfold specializationSize
  positivity

theorem specializationSize_mono : Monotone specializationSize := by
  intro a b hab
  unfold specializationSize
  gcongr
  omega

theorem eliminationStep_mono : Monotone eliminationStep := by
  intro a b hab
  exact eliminationSize_mono hab hab (specializationSize_mono hab)

theorem specialize_degree {σ : Type} (p : IntegerPolynomialSyntax (Option σ)) :
    p.specialize.bound ≤ polySize p := by
  induction p with
  | constant a => simp [IntegerPolynomialSyntax.specialize,PolynomialProgram.constant,polySize]
  | var i => cases i <;> simp [IntegerPolynomialSyntax.specialize,PolynomialProgram.constant,
      PolynomialProgram.indeterminate,polySize]
  | add p q hp hq => simp only [IntegerPolynomialSyntax.specialize,PolynomialProgram.add,polySize]; omega
  | mul p q hp hq => simp only [IntegerPolynomialSyntax.specialize,PolynomialProgram.mul,polySize]; omega
  | neg p hp => simp only [IntegerPolynomialSyntax.specialize,PolynomialProgram.neg,polySize]; omega
  | pow p n hp =>
    simp only [IntegerPolynomialSyntax.specialize,PolynomialProgram.pow,polySize]
    nlinarith [Nat.mul_le_mul_right n hp]

theorem pow_sum_budget (K a b : ℕ) (hK : 3 ≤ K) :
    1+K^a+K^b ≤ K^(1+a+b) := by
  have hA : 1 ≤ K^a := Nat.one_le_pow _ _ (by omega)
  have hB : 1 ≤ K^b := Nat.one_le_pow _ _ (by omega)
  have h1 := Nat.mul_le_mul_left (K^a) hB
  have h2 := Nat.mul_le_mul_left (K^b) hA
  have h3 := Nat.mul_le_mul_right (K^a*K^b) hK
  have h4 := Nat.mul_le_mul hA hB
  simp only [pow_add,pow_one]
  nlinarith only [h1,h2,h3,h4]

theorem specialize_coefficients {σ : Type} (p : IntegerPolynomialSyntax (Option σ))
    (L : ℕ) (hL : polySize p ≤ L) :
    CoeffBound p.specialize.coefficients ((8*(L+1))^(polySize p)) := by
  induction p with
  | constant a =>
    apply constant_size
    · simp only [exprSize,polySize,pow_one]; omega
    · simp only [polySize,pow_one]; omega
  | var i =>
    cases i with
    | none =>
      intro j
      simp only [IntegerPolynomialSyntax.specialize,PolynomialProgram.indeterminate,polySize,pow_one]
      split <;> simp only [exprSize] <;> omega
    | some i =>
      apply constant_size
      · simp only [exprSize,polySize,pow_one]; omega
      · simp only [polySize,pow_one]; omega
  | add p q hp hq =>
    have hLp : polySize p ≤ L := by simp only [polySize] at hL; omega
    have hLq : polySize q ≤ L := by simp only [polySize] at hL; omega
    have hP : 1 ≤ (8*(L+1))^polySize p := Nat.one_le_pow _ _ (by positivity)
    have hQ : 1 ≤ (8*(L+1))^polySize q := Nat.one_le_pow _ _ (by positivity)
    have hh := add_size
      (resize_size (hp hLp) hP (max p.specialize.bound q.specialize.bound))
      (resize_size (hq hLq) hQ (max p.specialize.bound q.specialize.bound))
    exact coeff_bound_mono hh (pow_sum_budget _ _ _ (by omega))
  | mul p q hp hq =>
    have hLp : polySize p ≤ L := by simp only [polySize] at hL; omega
    have hLq : polySize q ≤ L := by simp only [polySize] at hL; omega
    have hP : 1 ≤ (8*(L+1))^polySize p := Nat.one_le_pow _ _ (by positivity)
    have hQ : 1 ≤ (8*(L+1))^polySize q := Nat.one_le_pow _ _ (by positivity)
    have hstorage : p.specialize.bound+q.specialize.bound ≤ L := by
      have h1 := specialize_degree p
      have h2 := specialize_degree q
      simp only [polySize] at hL
      omega
    have hq' := coeff_bound_mono (hq hLq)
      (show (8*(L+1))^polySize q ≤ (8*(L+1))^polySize q*(8*(L+1))^polySize p by
        have hh := Nat.mul_le_mul_left ((8*(L+1))^polySize q) hP
        simpa using hh)
    have hh := mul_storage_size hstorage (hp hLp) hq' hP hQ
    simp only [IntegerPolynomialSyntax.specialize,PolynomialProgram.mul,polySize,pow_add,pow_one]
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh
  | neg p hp =>
    have hLp : polySize p ≤ L := by simp only [polySize] at hL; omega
    have hP : 1 ≤ (8*(L+1))^polySize p := Nat.one_le_pow _ _ (by positivity)
    apply coeff_bound_mono (neg_size (hp hLp))
    simp only [polySize,pow_add,pow_one]
    nlinarith only [hP]
  | pow p n hp =>
    have hLp : polySize p ≤ L := by
      simp only [polySize] at hL
      nlinarith
    have hP : 1 ≤ (8*(L+1))^polySize p := Nat.one_le_pow _ _ (by positivity)
    have hstorage : p.specialize.bound*n ≤ L := by
      have hh := Nat.mul_le_mul_right n (specialize_degree p)
      simp only [polySize] at hL
      nlinarith only [hh,hL]
    have hh := bounded_pow_size p.specialize.coefficients n L _ hstorage (hp hLp) hP
    apply coeff_bound_mono hh
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by omega : 1 ≤ 8*(L+1))
    simp only [polySize]
    nlinarith

theorem presentation_size {σ : Type} (p : PolynomialBooleanSyntax σ) :
    p.presentation.count ≤ formulaSize p ∧
      ∀ i, polySize (p.presentation.atoms i) ≤ formulaSize p := by
  induction p with
  | truth b =>
    constructor
    · simp [PolynomialBooleanSyntax.presentation,PolynomialAtomPresentation.truth,formulaSize]
    · intro i; exact Fin.elim0 i
  | zero p | positive p =>
    constructor
    · simp [PolynomialBooleanSyntax.presentation,PolynomialAtomPresentation.atom,formulaSize]
    · intro i; change polySize p ≤ 1+polySize p; omega
  | and p q hp hq | or p q hp hq =>
    constructor
    · change p.presentation.count+q.presentation.count ≤ 1+formulaSize p+formulaSize q
      omega
    · intro i
      change polySize (Fin.addCases p.presentation.atoms q.presentation.atoms i) ≤
        1+formulaSize p+formulaSize q
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [Fin.addCases_left] using (hp.2 j).trans (by omega)
      · simpa only [Fin.addCases_right] using (hq.2 j).trans (by omega)
  | not p hp =>
    constructor
    · change p.presentation.count ≤ 1+formulaSize p; omega
    · intro i; exact (hp.2 i).trans (by change formulaSize p ≤ 1+formulaSize p; omega)

/-- One explicit arithmetic function bounds the eliminated formula from the
input syntax size alone. No coefficients or output syntax are inspected. -/
theorem eliminateExists_size {σ : Type} (p : PolynomialBooleanSyntax (Option σ))
    (B : ℕ) (hB : formulaSize p ≤ B) :
    formulaSize p.eliminateExists ≤ eliminationStep B := by
  have hp := presentation_size p
  have hdeg (i) : (p.presentation.atoms i).specialize.bound ≤ B :=
    (specialize_degree _).trans ((hp.2 i).trans hB)
  have hcoeff (i) : CoeffBound (p.presentation.atoms i).specialize.coefficients (specializationSize B) := by
    apply coeff_bound_mono (specialize_coefficients _ B ((hp.2 i).trans hB))
    exact Nat.pow_le_pow_right (by omega : 1 ≤ 8*(B+1)) ((hp.2 i).trans hB)
  have hh := eliminateSigns_size (fun i => (p.presentation.atoms i).specialize)
    p.presentation.accept B (specializationSize B) hdeg hcoeff (specializationSize_pos B)
  exact hh.trans (eliminationSize_mono (hp.1.trans hB) le_rfl le_rfl)

end DiscreteEntropy.Template.QECost
