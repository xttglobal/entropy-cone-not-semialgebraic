/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.QECostProducts

/-! Explicit scalar size of one real-variable sign elimination.
Only polynomial count, static degree and coefficient-program size enter. -/
namespace DiscreteEntropy.Template.QECost
open Entropy

def querySize (n D B : ℕ) : ℕ :=
  1+3^n*(rootFactor (4*n*D)*(criticalFactor n D+exponentFactor n D+1)*B+3)

def eliminationSize (n D B : ℕ) : ℕ :=
  1+3^n*(7+2*n*(8^(divisionFactor D*B+2)+1)+8^(querySize n D B+1))

theorem criticalFactor_mono {n n' D D' : ℕ} (hn : n ≤ n') (hD : D ≤ D') :
    criticalFactor n D ≤ criticalFactor n' D' := by
  unfold criticalFactor
  gcongr
  omega

theorem exponentFactor_mono {n n' D D' : ℕ} (hn : n ≤ n') (hD : D ≤ D') :
    exponentFactor n D ≤ exponentFactor n' D' := by
  unfold exponentFactor
  gcongr
  omega

theorem querySize_mono {n n' D D' B B' : ℕ} (hn : n ≤ n') (hD : D ≤ D') (hB : B ≤ B') :
    querySize n D B ≤ querySize n' D' B' := by
  have hc := criticalFactor_mono hn hD
  have he := exponentFactor_mono hn hD
  have hr := rootFactor_mono (show 4*n*D ≤ 4*n'*D' by gcongr)
  unfold querySize
  gcongr <;> decide

theorem eliminationSize_mono {n n' D D' B B' : ℕ}
    (hn : n ≤ n') (hD : D ≤ D') (hB : B ≤ B') :
    eliminationSize n D B ≤ eliminationSize n' D' B' := by
  have hq := querySize_mono hn hD hB
  have hc : divisionFactor D ≤ divisionFactor D' := by unfold divisionFactor; gcongr
  unfold eliminationSize
  gcongr <;> decide

theorem allList_size {σ : Type} (ps : List (PolynomialBooleanSyntax σ)) (B : ℕ)
    (hp : ∀ p ∈ ps, formulaSize p ≤ B) :
    formulaSize (PolynomialBooleanSyntax.allList ps) ≤ 1+ps.length*(B+1) := by
  induction ps with
  | nil => simp [PolynomialBooleanSyntax.allList,formulaSize]
  | cons p ps ih =>
    have h0 := hp p (by simp)
    have ht := ih (fun q hq => hp q (by simp [hq]))
    simp only [PolynomialBooleanSyntax.allList,formulaSize,List.length_cons]
    nlinarith only [h0,ht]

theorem anyList_size {σ : Type} (ps : List (PolynomialBooleanSyntax σ)) (B : ℕ)
    (hp : ∀ p ∈ ps, formulaSize p ≤ B) :
    formulaSize (PolynomialBooleanSyntax.anyList ps) ≤ 1+ps.length*(B+1) := by
  induction ps with
  | nil => simp [PolynomialBooleanSyntax.anyList,formulaSize]
  | cons p ps ih =>
    have h0 := hp p (by simp)
    have ht := ih (fun q hq => hp q (by simp [hq]))
    simp only [PolynomialBooleanSyntax.anyList,formulaSize,List.length_cons]
    nlinarith only [h0,ht]

theorem allFin_size {σ : Type} {n : ℕ} (p : Fin n → PolynomialBooleanSyntax σ)
    (B : ℕ) (hp : ∀ i, formulaSize (p i) ≤ B) :
    formulaSize (PolynomialBooleanSyntax.allFin p) ≤ 1+n*(B+1) := by
  have hh := allList_size (List.ofFn p) B (by
    intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact hp i)
  simpa only [PolynomialBooleanSyntax.allFin,List.length_ofFn] using hh

theorem anyFin_size {σ : Type} {n : ℕ} (p : Fin n → PolynomialBooleanSyntax σ)
    (B : ℕ) (hp : ∀ i, formulaSize (p i) ≤ B) :
    formulaSize (PolynomialBooleanSyntax.anyFin p) ≤ 1+n*(B+1) := by
  have hh := anyList_size (List.ofFn p) B (by
    intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact hp i)
  simpa only [PolynomialBooleanSyntax.anyFin,List.length_ofFn] using hh

theorem sumList_size {σ : Type} (ps : List (RationalExpressionSyntax σ)) (B : ℕ)
    (hp : ∀ p ∈ ps, exprSize p ≤ B) :
    exprSize (RationalExpressionSyntax.sumList ps) ≤ 1+ps.length*(B+1) := by
  induction ps with
  | nil => simp [RationalExpressionSyntax.sumList,exprSize]
  | cons p ps ih =>
    have h0 := hp p (by simp)
    have ht := ih (fun q hq => hp q (by simp [hq]))
    simp only [RationalExpressionSyntax.sumList,List.foldr_cons,exprSize,List.length_cons] at ht ⊢
    nlinarith only [h0,ht]

theorem sumFin_size {σ : Type} {n : ℕ} (p : Fin n → RationalExpressionSyntax σ)
    (B : ℕ) (hp : ∀ i, exprSize (p i) ≤ B) :
    exprSize (RationalExpressionSyntax.sumFin p) ≤ 1+n*(B+1) := by
  have hh := sumList_size (List.ofFn p) B (by
    intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact hp i)
  simpa only [RationalExpressionSyntax.sumFin,List.length_ofFn] using hh

theorem signFormula_size {σ : Type} (p : RationalExpressionSyntax σ) (s : SignType)
    (B : ℕ) (hp : exprSize p ≤ B) : formulaSize (p.signFormula s) ≤ 8^(B+2) := by
  cases s with
  | zero =>
    apply (zeroFormula_size p).trans
    exact Nat.pow_le_pow_right (by decide) (by omega)
  | pos =>
    apply (positiveFormula_size p).trans
    exact Nat.pow_le_pow_right (by decide) (by omega)
  | neg =>
    apply (positiveFormula_size (RationalExpressionSyntax.neg p)).trans
    apply Nat.pow_le_pow_right (by decide)
    simp only [exprSize]
    omega

theorem family_rootQuery_size {σ : Type} {n : ℕ} (p : Fin n → PolynomialProgram σ)
    (D B : ℕ) (hD : ∀ i, (p i).bound ≤ D)
    (hp : ∀ i, CoeffBound (p i).coefficients B) (hB : 1 ≤ B) (e : Fin n → Fin 3) :
    exprSize (PolynomialProgram.rootQuery (PolynomialProgram.critical (PolynomialProgram.familyProduct p))
      (PolynomialProgram.exponentProduct p e)) ≤
        rootFactor (4*n*D)*(criticalFactor n D+exponentFactor n D+1)*B := by
  let C := criticalFactor n D+exponentFactor n D+1
  have hCB : B ≤ C*B := by dsimp [C]; nlinarith
  have hH := critical_family_size p D B hD hp hB
  have hQ := exponentProduct_size p D B hD hp hB e
  have hH' := coeff_bound_mono hH
    (show criticalFactor n D*B ≤ C*B by dsimp [C]; nlinarith)
  have hQ' := coeff_bound_mono hQ
    (show exponentFactor n D*B ≤ C*B by dsimp [C]; nlinarith)
  have hh := rootQuery_size hH' hQ' (hB.trans hCB)
  have hdH := critical_degree _ (n*D) (familyProduct_degree p D hD)
  have hdQ := exponentProduct_degree p D hD e
  have hd : (PolynomialProgram.critical (PolynomialProgram.familyProduct p)).bound+
      (PolynomialProgram.exponentProduct p e).bound ≤ 4*n*D := by nlinarith only [hdH,hdQ]
  apply hh.trans
  have hm := Nat.mul_le_mul_right (C*B) (rootFactor_mono hd)
  simpa only [Nat.mul_assoc] using hm

theorem rootPatternCount_size {σ : Type} {n : ℕ} (p : Fin n → PolynomialProgram σ)
    (D B : ℕ) (hD : ∀ i, (p i).bound ≤ D)
    (hp : ∀ i, CoeffBound (p i).coefficients B) (hB : 1 ≤ B) (s : Fin n → SignType) :
    exprSize (PolynomialProgram.rootPatternCount
      (PolynomialProgram.critical (PolynomialProgram.familyProduct p)) p s) ≤ querySize n D B := by
  apply sumFin_size
  intro j
  have hh := family_rootQuery_size p D B hD hp hB (PolynomialProgram.exponentVector j)
  simp only [exprSize]
  omega

theorem realizablePattern_size {σ : Type} {n : ℕ} (p : Fin n → PolynomialProgram σ)
    (D B : ℕ) (hD : ∀ i, (p i).bound ≤ D)
    (hp : ∀ i, CoeffBound (p i).coefficients B) (hB : 1 ≤ B) (s : Fin n → SignType) :
    formulaSize (PolynomialProgram.realizablePattern p s) ≤
      4+2*n*(8^(divisionFactor D*B+2)+1)+8^(querySize n D B+1) := by
  have htail (negative : Bool) (i : Fin n) :
      formulaSize ((BoundedPolynomialSyntax.endpoint negative (p i).coefficients).signFormula (s i)) ≤
        8^(divisionFactor D*B+2) := by
    apply signFormula_size
    apply (endpoint_size negative (hp i) hB).trans
    have hh : divisionFactor (p i).bound ≤ divisionFactor D := by unfold divisionFactor; gcongr; exact hD i
    exact Nat.mul_le_mul_right B hh
  have ht := allFin_size _ _ (htail false)
  have hb := allFin_size _ _ (htail true)
  have hr := positiveFormula_size (PolynomialProgram.rootPatternCount
    (PolynomialProgram.critical (PolynomialProgram.familyProduct p)) p s)
  have hq := rootPatternCount_size p D B hD hp hB s
  have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 8) (Nat.add_le_add_right hq 1)
  simp only [PolynomialProgram.realizablePattern,formulaSize]
  change _ ≤ _ at hr
  simp only [BoundedPolynomialSyntax.endpoint,Bool.false_eq_true,if_false,if_true] at ht hb
  change formulaSize (PolynomialProgram.rootPattern _ p s) ≤ _ at hr
  nlinarith only [ht,hb,hr,hpow]

/-- A one-variable eliminator with arbitrary sign acceptance, zero input
polynomials and unbounded coefficients has this explicit scalar output size. -/
theorem eliminateSigns_size {σ : Type} {n : ℕ} (p : Fin n → PolynomialProgram σ)
    (accept : (Fin n → SignType) → Bool) (D B : ℕ)
    (hD : ∀ i, (p i).bound ≤ D) (hp : ∀ i, CoeffBound (p i).coefficients B) (hB : 1 ≤ B) :
    formulaSize (PolynomialProgram.eliminateSigns p accept) ≤ eliminationSize n D B := by
  calc
    _ ≤ 1+3^n*((6+2*n*(8^(divisionFactor D*B+2)+1)+8^(querySize n D B+1))+1) := by
      apply anyFin_size
      intro j
      have hh := realizablePattern_size p D B hD hp hB (PolynomialProgram.signVector j)
      simp only [formulaSize]
      omega
    _ = eliminationSize n D B := by unfold eliminationSize; ring

end DiscreteEntropy.Template.QECost
