/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.EntropyTemplateSyntax

/-! Scalar size bounds for the executable rational-expression compiler.
Literal coefficient magnitudes and variable names do not count as resources. -/
namespace DiscreteEntropy.Template.QECost
open Entropy

def polySize {σ : Type} : IntegerPolynomialSyntax σ → ℕ
  | .constant _ => 1
  | .var _ => 1
  | .add p q | .mul p q => 1+polySize p+polySize q
  | .neg p => 1+polySize p
  | .pow p n => (n+1)*(polySize p+1)

def formulaSize {σ : Type} : PolynomialBooleanSyntax σ → ℕ
  | .truth _ => 1
  | .zero p | .positive p => 1+polySize p
  | .and p q | .or p q => 1+formulaSize p+formulaSize q
  | .not p => 1+formulaSize p

def exprSize {σ : Type} : RationalExpressionSyntax σ → ℕ
  | .constant _ | .var _ => 1
  | .add p q | .mul p q => 1+exprSize p+exprSize q
  | .neg p | .inv p => 1+exprSize p
  | .chooseZero p t e | .choosePositive p t e => 1+exprSize p+exprSize t+exprSize e

def fractionSize {σ : Type} (p : PolynomialFractionSyntax σ) : ℕ :=
  1+polySize p.numerator+polySize p.denominator

def treeSize {σ α : Type} (w : α → ℕ) : PolynomialDecisionTree σ α → ℕ
  | .leaf a => w a
  | .branch c t e => 1+formulaSize c+treeSize w t+treeSize w e

theorem polySize_pos {σ : Type} (p : IntegerPolynomialSyntax σ) : 0 < polySize p := by
  cases p <;> simp only [polySize] <;> positivity

theorem formulaSize_pos {σ : Type} (p : PolynomialBooleanSyntax σ) : 0 < formulaSize p := by
  cases p <;> simp only [formulaSize] <;> omega

theorem exprSize_pos {σ : Type} (p : RationalExpressionSyntax σ) : 0 < exprSize p := by
  cases p <;> simp only [exprSize] <;> omega

theorem fractionSize_ge_three {σ : Type} (p : PolynomialFractionSyntax σ) :
    3 ≤ fractionSize p := by
  have hn := polySize_pos p.numerator
  have hd := polySize_pos p.denominator
  dsimp [fractionSize]
  omega

theorem treeSize_pos {σ α : Type} (w : α → ℕ) (hw : ∀ a, 0 < w a)
    (t : PolynomialDecisionTree σ α) : 0 < treeSize w t := by
  cases t with
  | leaf a => exact hw a
  | branch c t e => simp only [treeSize]; omega

theorem degree_le_polySize {σ : Type} (p : IntegerPolynomialSyntax σ) :
    degree p ≤ polySize p := by
  induction p with
  | constant _ | var _ => simp [degree,polySize]
  | add p q hp hq => simp only [degree,polySize]; omega
  | mul p q hp hq => simp only [degree,polySize]; omega
  | neg p hp => simp only [degree,polySize]; omega
  | pow p n hp =>
    simp only [degree,polySize]
    nlinarith [Nat.mul_le_mul_right n hp]

theorem count_le_formulaSize {σ : Type} (p : PolynomialBooleanSyntax σ) :
    count p ≤ formulaSize p := by
  induction p <;> simp_all [count,formulaSize] <;> omega

theorem degreeBudget_le_formulaSize {σ : Type} (p : PolynomialBooleanSyntax σ) :
    degreeBudget p ≤ formulaSize p := by
  induction p with
  | truth b => simp [degreeBudget,formulaSize]
  | zero p | positive p =>
    simp only [degreeBudget,formulaSize]
    exact (degree_le_polySize p).trans (by omega)
  | and p q hp hq | or p q hp hq => simp only [degreeBudget,formulaSize]; omega
  | not p hp => simp only [degreeBudget,formulaSize]; omega

theorem treeSize_bind_le {σ α β : Type} (w : α → ℕ) (v : β → ℕ)
    (t : PolynomialDecisionTree σ α) (f : α → PolynomialDecisionTree σ β)
    (K : ℕ) (hK : 1 ≤ K) (hf : ∀ a, treeSize v (f a) ≤ K*w a) :
    treeSize v (t.bind f) ≤ K*treeSize w t := by
  induction t with
  | leaf a => exact hf a
  | branch c t e ht he =>
    simp only [PolynomialDecisionTree.bind,treeSize]
    have hh := Nat.mul_le_mul_right (1+formulaSize c) hK
    nlinarith only [ht,he,hh]

theorem treeSize_map_le {σ α β : Type} (w : α → ℕ) (v : β → ℕ)
    (t : PolynomialDecisionTree σ α) (f : α → β)
    (K : ℕ) (hK : 1 ≤ K) (hf : ∀ a, v (f a) ≤ K*w a) :
    treeSize v (t.map f) ≤ K*treeSize w t :=
  treeSize_bind_le w v t (fun a => .leaf (f a)) K hK hf

theorem fraction_add_size {σ : Type} (p q : PolynomialFractionSyntax σ) :
    fractionSize (p.add q) ≤ 4*fractionSize p*fractionSize q := by
  have hp := polySize_pos p.numerator
  simp only [PolynomialFractionSyntax.add,fractionSize,polySize]
  nlinarith [Nat.zero_le (polySize p.numerator*polySize q.numerator),
    Nat.zero_le (polySize p.denominator*polySize q.denominator),
    Nat.zero_le (polySize p.numerator*polySize q.denominator),
    Nat.zero_le (polySize p.denominator*polySize q.numerator)]

theorem fraction_mul_size {σ : Type} (p q : PolynomialFractionSyntax σ) :
    fractionSize (p.mul q) ≤ 4*fractionSize p*fractionSize q := by
  simp only [PolynomialFractionSyntax.mul,fractionSize,polySize]
  nlinarith [Nat.zero_le (polySize p.numerator*polySize q.numerator),
    Nat.zero_le (polySize p.denominator*polySize q.denominator),
    Nat.zero_le (polySize p.numerator*polySize q.denominator),
    Nat.zero_le (polySize p.denominator*polySize q.numerator)]

theorem fraction_neg_size {σ : Type} (p : PolynomialFractionSyntax σ) :
    fractionSize p.neg ≤ 2*fractionSize p := by
  simp only [PolynomialFractionSyntax.neg,fractionSize,polySize]
  omega

theorem fraction_inv_size {σ : Type} (p : PolynomialFractionSyntax σ) :
    fractionSize p.inv=fractionSize p := by
  simp only [PolynomialFractionSyntax.inv,fractionSize]
  omega

theorem branch_binary_size {σ : Type} (p q : RationalBranchSyntax σ)
    (f : PolynomialFractionSyntax σ → PolynomialFractionSyntax σ → PolynomialFractionSyntax σ)
    (hf : ∀ a b, fractionSize (f a b) ≤ 4*fractionSize a*fractionSize b) :
    treeSize fractionSize (p.bind (fun a => q.map (f a))) ≤
      4*treeSize fractionSize p*treeSize fractionSize q := by
  have hp (a : PolynomialFractionSyntax σ) : 0 < fractionSize a :=
    lt_of_lt_of_le (by decide : 0 < 3) (fractionSize_ge_three a)
  have hq := treeSize_pos fractionSize hp q
  have hh := treeSize_bind_le fractionSize fractionSize p (fun a => q.map (f a))
    (4*treeSize fractionSize q) (by omega) (fun a => by
      have ha := treeSize_map_le fractionSize fractionSize q (f a)
        (4*fractionSize a) (by have := hp a; omega) (hf a)
      simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using ha)
  nlinarith only [hh]

theorem tree_test_size {σ α : Type} (w : α → ℕ) (t : PolynomialDecisionTree σ α)
    (f : α → PolynomialBooleanSyntax σ) (hf : ∀ a, formulaSize (f a) ≤ 4*w a) :
    formulaSize (t.test f) ≤ 4*treeSize w t := by
  induction t with
  | leaf a => exact hf a
  | branch c t e ht he =>
    simp only [PolynomialDecisionTree.test,formulaSize,treeSize]
    omega

theorem branch_zero_size {σ : Type} (p : RationalBranchSyntax σ) :
    formulaSize p.zeroTest ≤ 4*treeSize fractionSize p := by
  apply tree_test_size fractionSize p
  intro a
  simp only [formulaSize,fractionSize]
  omega

theorem branch_positive_size {σ : Type} (p : RationalBranchSyntax σ) :
    formulaSize p.positiveTest ≤ 4*treeSize fractionSize p := by
  apply tree_test_size fractionSize p
  intro a
  simp only [formulaSize,polySize,fractionSize]
  omega

theorem branch_inv_size {σ : Type} (p : RationalBranchSyntax σ) :
    treeSize fractionSize p.inv ≤ 4*treeSize fractionSize p := by
  apply treeSize_bind_le fractionSize fractionSize p _ 4 (by decide)
  intro a
  have ha := fractionSize_ge_three a
  simp only [treeSize,formulaSize,PolynomialFractionSyntax.literal,
    PolynomialFractionSyntax.inv,fractionSize,polySize] at ha ⊢
  omega

theorem branch_neg_size {σ : Type} (p : RationalBranchSyntax σ) :
    treeSize fractionSize p.neg ≤ 2*treeSize fractionSize p :=
  treeSize_map_le fractionSize fractionSize p PolynomialFractionSyntax.neg 2
    (by decide) fraction_neg_size

/-- Compiling a rational program needs at most a single exponential in its
syntax size, uniformly over coefficient values and all branch degeneracies. -/
theorem compile_size {σ : Type} (p : RationalExpressionSyntax σ) :
    treeSize fractionSize p.compile ≤ 8^(exprSize p) := by
  induction p with
  | constant q => simp [RationalExpressionSyntax.compile,RationalBranchSyntax.literal,
      treeSize,fractionSize,PolynomialFractionSyntax.literal,polySize,exprSize]
  | var i => simp [RationalExpressionSyntax.compile,RationalBranchSyntax.polynomial,
      treeSize,fractionSize,PolynomialFractionSyntax.polynomial,polySize,exprSize]
  | add p q hp hq =>
    have hh := branch_binary_size p.compile q.compile PolynomialFractionSyntax.add fraction_add_size
    have hm := Nat.mul_le_mul hp hq
    simp only [RationalExpressionSyntax.compile,exprSize,pow_add,pow_one]
    exact hh.trans (by nlinarith only [hm])
  | mul p q hp hq =>
    have hh := branch_binary_size p.compile q.compile PolynomialFractionSyntax.mul fraction_mul_size
    have hm := Nat.mul_le_mul hp hq
    simp only [RationalExpressionSyntax.compile,exprSize,pow_add,pow_one]
    exact hh.trans (by nlinarith only [hm])
  | neg p hp =>
    have hh := branch_neg_size p.compile
    simp only [RationalExpressionSyntax.compile,exprSize,pow_add,pow_one]
    nlinarith only [hh,hp]
  | inv p hp =>
    have hh := branch_inv_size p.compile
    simp only [RationalExpressionSyntax.compile,exprSize,pow_add,pow_one]
    nlinarith only [hh,hp]
  | chooseZero p t e hp ht he | choosePositive p t e hp ht he =>
    have hzero := branch_zero_size p.compile
    have hpos := branch_positive_size p.compile
    have hP : 1 ≤ 8^exprSize p := Nat.one_le_pow _ _ (by decide)
    have hT : 1 ≤ 8^exprSize t := Nat.one_le_pow _ _ (by decide)
    have hE : 1 ≤ 8^exprSize e := Nat.one_le_pow _ _ (by decide)
    simp only [RationalExpressionSyntax.compile,exprSize,treeSize,pow_add,pow_one]
    have hPT := Nat.mul_le_mul_left (8^exprSize p) hT
    have hPE := Nat.mul_le_mul_left (8^exprSize p) hE
    have hTE := Nat.mul_le_mul_left (8^exprSize t) hE
    have hPTE := Nat.mul_le_mul_left (8^exprSize p) hTE
    have hTP := Nat.mul_le_mul_left (8^exprSize t) hP
    have hEP := Nat.mul_le_mul_left (8^exprSize e) hP
    have hEPt := Nat.mul_le_mul_left (8^exprSize e) hPT
    nlinarith only [hp,ht,he,hzero,hpos,hP,hT,hE,hPT,hPE,hTE,hPTE,hTP,hEP,hEPt]

theorem zeroFormula_size {σ : Type} (p : RationalExpressionSyntax σ) :
    formulaSize p.zeroFormula ≤ 8^(exprSize p+1) := by
  have hh := branch_zero_size p.compile
  have hc := compile_size p
  simp only [RationalExpressionSyntax.zeroFormula,pow_succ]
  omega

theorem positiveFormula_size {σ : Type} (p : RationalExpressionSyntax σ) :
    formulaSize p.positiveFormula ≤ 8^(exprSize p+1) := by
  have hh := branch_positive_size p.compile
  have hc := compile_size p
  simp only [RationalExpressionSyntax.positiveFormula,pow_succ]
  omega

end DiscreteEntropy.Template.QECost
