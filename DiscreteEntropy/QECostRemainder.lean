/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.QECostBasic

/-! Arithmetic scalar bounds for the finite polynomial remainder program. -/
namespace DiscreteEntropy.Template.QECost
open Entropy

def CoeffBound {σ : Type} {D : ℕ} (p : BoundedPolynomialSyntax σ D) (B : ℕ) : Prop :=
  ∀ i, exprSize (p i) ≤ B

def divisionFactor (D : ℕ) : ℕ := 32*(D+1)^2
def monicFactor (D : ℕ) : ℕ := 64*(D+1)^2
def remainderFactor (D : ℕ) : ℕ := (monicFactor D)^(D+2)

theorem divisionFactor_pos (D : ℕ) : 0 < divisionFactor D := by
  unfold divisionFactor
  positivity

theorem monicFactor_eq (D : ℕ) : monicFactor D=2*divisionFactor D := by
  unfold monicFactor divisionFactor
  ring

theorem coeff_bound_mono {σ : Type} {D B C : ℕ} {p : BoundedPolynomialSyntax σ D}
    (hp : CoeffBound p B) (hBC : B ≤ C) : CoeffBound p C := fun i => (hp i).trans hBC

theorem coefficient_size {σ : Type} {D B : ℕ} {p : BoundedPolynomialSyntax σ D}
    (hp : CoeffBound p B) (hB : 1 ≤ B) (i : ℕ) :
    exprSize (BoundedPolynomialSyntax.coefficient p i) ≤ B := by
  unfold BoundedPolynomialSyntax.coefficient
  split
  · exact hp _
  · exact hB

theorem degreeScan_size {σ : Type} (c : ℕ → RationalExpressionSyntax σ)
    (B : ℕ) (hc : ∀ i, exprSize (c i) ≤ B) (D : ℕ) :
    exprSize (RationalExpressionSyntax.degreeScan c D) ≤ 1+D*(B+2) := by
  induction D with
  | zero => simp [RationalExpressionSyntax.degreeScan,exprSize]
  | succ D ih =>
    simp only [RationalExpressionSyntax.degreeScan,exprSize]
    have hh := hc (D+1)
    nlinarith only [hh,ih]

theorem leadingScan_size {σ : Type} (c : ℕ → RationalExpressionSyntax σ)
    (B : ℕ) (hc : ∀ i, exprSize (c i) ≤ B) (D : ℕ) :
    exprSize (RationalExpressionSyntax.leadingScan c D) ≤ B+D*(2*B+1) := by
  induction D with
  | zero => simpa only [RationalExpressionSyntax.leadingScan,Nat.zero_mul,Nat.add_zero] using hc 0
  | succ D ih =>
    simp only [RationalExpressionSyntax.leadingScan,exprSize]
    have hh := hc (D+1)
    nlinarith only [hh,ih]

theorem selectNat_size {σ : Type} (key : RationalExpressionSyntax σ)
    (f : ℕ → RationalExpressionSyntax σ) (K F : ℕ)
    (hk : exprSize key ≤ K) (hf : ∀ i, exprSize (f i) ≤ F) (D : ℕ) :
    exprSize (RationalExpressionSyntax.selectNat key f D) ≤ F+D*(K+F+4) := by
  induction D with
  | zero => simpa only [RationalExpressionSyntax.selectNat,Nat.zero_mul,Nat.add_zero] using hf 0
  | succ D ih =>
    simp only [RationalExpressionSyntax.selectNat,exprSize]
    have hh := hf (D+1)
    nlinarith only [hk,hh,ih]

theorem degree_program_size {σ : Type} {D B : ℕ} {p : BoundedPolynomialSyntax σ D}
    (hp : CoeffBound p B) (hB : 1 ≤ B) :
    exprSize (BoundedPolynomialSyntax.degree p) ≤ 4*(D+1)*B := by
  have hh := degreeScan_size _ B (coefficient_size hp hB) D
  apply hh.trans
  nlinarith [Nat.mul_le_mul_left D hB]

theorem leading_size {σ : Type} {D B : ℕ} {p : BoundedPolynomialSyntax σ D}
    (hp : CoeffBound p B) (hB : 1 ≤ B) :
    exprSize (BoundedPolynomialSyntax.leading p) ≤ 4*(D+1)*B := by
  have hh := leadingScan_size _ B (coefficient_size hp hB) D
  apply hh.trans
  nlinarith [Nat.mul_le_mul_left D hB]

theorem degreeGap_size {σ : Type} {D B : ℕ} {p q : BoundedPolynomialSyntax σ D}
    (hp : CoeffBound p B) (hq : CoeffBound q B) (hB : 1 ≤ B) :
    exprSize (BoundedPolynomialSyntax.degreeGap p q) ≤ 10*(D+1)*B := by
  have h1 := degree_program_size hp hB
  have h2 := degree_program_size hq hB
  simp only [BoundedPolynomialSyntax.degreeGap,exprSize]
  nlinarith only [h1,h2,hB]

theorem shiftedCoefficient_size {σ : Type} {D B A : ℕ}
    {q : BoundedPolynomialSyntax σ D} (hq : CoeffBound q B) (hB : 1 ≤ B)
    (a : RationalExpressionSyntax σ) (ha : exprSize a ≤ A) (j i : ℕ) :
    exprSize (BoundedPolynomialSyntax.shiftedCoefficient q a j i) ≤ 1+B+A := by
  unfold BoundedPolynomialSyntax.shiftedCoefficient
  split
  · simp only [exprSize]
    have hh := coefficient_size hq hB (i-j)
    omega
  · simp only [exprSize]
    omega

theorem divisionStep_size {σ : Type} {D B : ℕ} {p q : BoundedPolynomialSyntax σ D}
    (hp : CoeffBound p B) (hq : CoeffBound q B) (hB : 1 ≤ B) :
    CoeffBound (BoundedPolynomialSyntax.divisionStep p q) (divisionFactor D*B) := by
  intro i
  have hlead := leading_size hp hB
  have hgap := degreeGap_size hp hq hB
  have hshift (j : ℕ) : exprSize
      (BoundedPolynomialSyntax.shiftedCoefficient q (BoundedPolynomialSyntax.leading p) j i.val) ≤
        6*(D+1)*B := by
    apply (shiftedCoefficient_size hq hB _ hlead j i.val).trans
    nlinarith only [hB]
  have hs := selectNat_size _ _ _ _ hgap hshift D
  have hi := hp i
  simp only [BoundedPolynomialSyntax.divisionStep,exprSize]
  unfold divisionFactor
  nlinarith [Nat.mul_le_mul_left D hB,Nat.zero_le (D^2*B)]

theorem normalize_size {σ : Type} {D B : ℕ} {q : BoundedPolynomialSyntax σ D}
    (hq : CoeffBound q B) (hB : 1 ≤ B) :
    CoeffBound (BoundedPolynomialSyntax.normalize q) (divisionFactor D*B) := by
  intro i
  have hh := leading_size hq hB
  have hi := hq i
  simp only [BoundedPolynomialSyntax.normalize,BoundedPolynomialSyntax.scale,exprSize]
  unfold divisionFactor
  nlinarith [Nat.zero_le (D^2*B)]

theorem monic_local_size {σ : Type} {D B : ℕ} {p q : BoundedPolynomialSyntax σ D}
    (hp : CoeffBound p B) (hq : CoeffBound q B) (hB : 1 ≤ B) (i : Fin (D+1)) :
    2+exprSize (BoundedPolynomialSyntax.leading p)+
      exprSize (BoundedPolynomialSyntax.degreeGap q p)+2*exprSize (p i) ≤ divisionFactor D*B := by
  have hl := leading_size hp hB
  have hg := degreeGap_size hq hp hB
  have hi := hp i
  unfold divisionFactor
  nlinarith [Nat.zero_le (D^2*B)]

theorem geometric_step (C B n : ℕ) (hC : 1 ≤ C) :
    C*B+(2*C)^n*(C*B) ≤ (2*C)^(n+1)*B := by
  have hh := Nat.one_le_pow n (2*C) (by omega)
  have hm := Nat.mul_le_mul_right (C*B) hh
  rw [pow_succ]
  nlinarith only [hm]

theorem monicRemainderFuel_size {σ : Type} {D : ℕ} (n : ℕ) :
    ∀ (p q : BoundedPolynomialSyntax σ D) (B : ℕ),
      CoeffBound p B → CoeffBound q B → 1 ≤ B →
        CoeffBound (BoundedPolynomialSyntax.monicRemainderFuel n p q) ((monicFactor D)^n*B) := by
  induction n with
  | zero => intro p q B hp hq hB; simpa [BoundedPolynomialSyntax.monicRemainderFuel] using hp
  | succ n ih =>
    intro p q B hp hq hB
    have hC : 1 ≤ divisionFactor D := divisionFactor_pos D
    have hBC : B ≤ divisionFactor D*B := by nlinarith only [hC]
    have hd := divisionStep_size hp hq hB
    have hr := ih _ q (divisionFactor D*B) hd (coeff_bound_mono hq hBC) (hB.trans hBC)
    intro i
    have hi := hr i
    have hl := monic_local_size hp hq hB i
    have hs := geometric_step (divisionFactor D) B n hC
    rw [← monicFactor_eq] at hs
    simp only [BoundedPolynomialSyntax.monicRemainderFuel,BoundedPolynomialSyntax.chooseZero,
      BoundedPolynomialSyntax.choosePositive,exprSize]
    omega

theorem remainder_size {σ : Type} {D B : ℕ} {p q : BoundedPolynomialSyntax σ D}
    (hp : CoeffBound p B) (hq : CoeffBound q B) (hB : 1 ≤ B) :
    CoeffBound (BoundedPolynomialSyntax.remainder p q) (remainderFactor D*B) := by
  have hC : 1 ≤ divisionFactor D := divisionFactor_pos D
  have hBC : B ≤ divisionFactor D*B := by nlinarith only [hC]
  have hn := normalize_size hq hB
  have hr := monicRemainderFuel_size (D+1) p _ (divisionFactor D*B)
    (coeff_bound_mono hp hBC) hn (hB.trans hBC)
  intro i
  have hl := leading_size hq hB
  have hi := hp i
  have hc : 1+exprSize (BoundedPolynomialSyntax.leading q)+exprSize (p i) ≤ divisionFactor D*B := by
    unfold divisionFactor
    nlinarith [Nat.zero_le (D^2*B)]
  have hs := geometric_step (divisionFactor D) B (D+1) hC
  rw [← monicFactor_eq] at hs
  have he : D+1+1=D+2 := by omega
  rw [he] at hs
  have hh := hr i
  simp only [BoundedPolynomialSyntax.remainder,BoundedPolynomialSyntax.chooseZero,exprSize,
    remainderFactor]
  omega

end DiscreteEntropy.Template.QECost
