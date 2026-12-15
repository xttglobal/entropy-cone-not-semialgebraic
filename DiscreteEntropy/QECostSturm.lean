/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.QECostRemainder

/-! A closed arithmetic bound for every finite Sturm root-query program. -/
namespace DiscreteEntropy.Template.QECost
open Entropy

def rootFactor (D : ℕ) : ℕ := 28*(D+1)*(4*remainderFactor D)^(D+2)

theorem remainderFactor_ge (D : ℕ) : 2*divisionFactor D ≤ remainderFactor D := by
  have hM : 1 ≤ monicFactor D := by rw [monicFactor_eq]; have := divisionFactor_pos D; omega
  have hh := Nat.pow_le_pow_right hM (by omega : 1 ≤ D+2)
  simpa only [pow_one,monicFactor_eq,remainderFactor] using hh

theorem remainderFactor_pos (D : ℕ) : 0 < remainderFactor D := by
  have hh := remainderFactor_ge D
  have hc := divisionFactor_pos D
  omega

theorem remainderFactor_mono : Monotone remainderFactor := by
  intro d e hde
  have hm : monicFactor d ≤ monicFactor e := by unfold monicFactor; nlinarith
  have hM : 1 ≤ monicFactor e := by
    rw [monicFactor_eq]
    have := divisionFactor_pos e
    omega
  exact (Nat.pow_le_pow_left hm (d+2)).trans
    (Nat.pow_le_pow_right hM (by omega : d+2 ≤ e+2))

theorem rootFactor_pos (D : ℕ) : 0 < rootFactor D := by
  have hh := remainderFactor_pos D
  unfold rootFactor
  positivity

theorem rootFactor_mono : Monotone rootFactor := by
  intro d e hde
  have hr := remainderFactor_mono hde
  have hp := remainderFactor_pos e
  unfold rootFactor
  gcongr
  omega

theorem resize_size {σ : Type} {D B : ℕ} {p : BoundedPolynomialSyntax σ D}
    (hp : CoeffBound p B) (hB : 1 ≤ B) (E : ℕ) :
    CoeffBound (BoundedPolynomialSyntax.resize E p) B :=
  fun i => coefficient_size hp hB i.val

theorem constant_size {σ : Type} {D B : ℕ} (a : RationalExpressionSyntax σ)
    (ha : exprSize a ≤ B) (hB : 1 ≤ B) :
    CoeffBound (BoundedPolynomialSyntax.constant (D := D) a) B := by
  intro i
  unfold BoundedPolynomialSyntax.constant
  split
  · exact ha
  · exact hB

theorem neg_size {σ : Type} {D B : ℕ} {p : BoundedPolynomialSyntax σ D}
    (hp : CoeffBound p B) : CoeffBound (BoundedPolynomialSyntax.neg p) (B+1) := by
  intro i
  have hi := hp i
  simp only [BoundedPolynomialSyntax.neg,exprSize]
  omega

theorem add_size {σ : Type} {D B C : ℕ} {p q : BoundedPolynomialSyntax σ D}
    (hp : CoeffBound p B) (hq : CoeffBound q C) :
    CoeffBound (BoundedPolynomialSyntax.add p q) (1+B+C) := by
  intro i
  have hi := hp i
  have hj := hq i
  simp only [BoundedPolynomialSyntax.add,exprSize]
  omega

theorem derivative_size {σ : Type} {D B : ℕ} {p : BoundedPolynomialSyntax σ D}
    (hp : CoeffBound p B) (hB : 1 ≤ B) :
    CoeffBound (BoundedPolynomialSyntax.derivative p) (B+2) := by
  intro i
  have hh := coefficient_size hp hB (i.val+1)
  simp only [BoundedPolynomialSyntax.derivative,exprSize]
  omega

theorem sumRange_size {σ : Type} (f : ℕ → RationalExpressionSyntax σ)
    (B : ℕ) (hf : ∀ i, exprSize (f i) ≤ B) (n : ℕ) :
    exprSize (RationalExpressionSyntax.sumRange f n) ≤ 1+n*(B+1) := by
  induction n with
  | zero => simp [RationalExpressionSyntax.sumRange,exprSize]
  | succ n ih =>
    have hh := hf n
    simp only [RationalExpressionSyntax.sumRange,exprSize]
    nlinarith only [hh,ih]

theorem mul_size {σ : Type} {D E B C : ℕ} {p : BoundedPolynomialSyntax σ D}
    {q : BoundedPolynomialSyntax σ E} (hp : CoeffBound p B) (hq : CoeffBound q C)
    (hB : 1 ≤ B) (hC : 1 ≤ C) :
    CoeffBound (BoundedPolynomialSyntax.mul p q) (1+(D+E+1)*(2+B+C)) := by
  intro i
  have hh (j : ℕ) : exprSize (RationalExpressionSyntax.mul
      (BoundedPolynomialSyntax.coefficient p j)
      (BoundedPolynomialSyntax.coefficient q (i.val-j))) ≤ 1+B+C := by
    have h1 := coefficient_size hp hB j
    have h2 := coefficient_size hq hC (i.val-j)
    simp only [exprSize]
    omega
  have hs := sumRange_size _ _ hh (i.val+1)
  apply hs.trans
  have hi := i.isLt
  nlinarith [Nat.mul_le_mul_right (2+B+C) (by omega : i.val+1 ≤ D+E+1)]

theorem sturmSign_size {σ : Type} (a : RationalExpressionSyntax σ) :
    exprSize a.sturmSign=5+2*exprSize a := by
  simp only [RationalExpressionSyntax.sturmSign,exprSize]
  omega

theorem endpoint_size {σ : Type} {D B : ℕ} (negative : Bool)
    {p : BoundedPolynomialSyntax σ D} (hp : CoeffBound p B) (hB : 1 ≤ B) :
    exprSize (BoundedPolynomialSyntax.endpoint negative p) ≤ divisionFactor D*B := by
  have hl := leading_size hp hB
  have hd := degree_program_size hp hB
  have hs := selectNat_size (BoundedPolynomialSyntax.degree p)
    (fun n => .constant (if Even n then 1 else -1)) (4*(D+1)*B) 1 hd (fun _ => by rfl) D
  cases negative <;>
    simp only [BoundedPolynomialSyntax.endpoint,Bool.false_eq_true,if_false,if_true,
      BoundedPolynomialSyntax.positiveInfinity,BoundedPolynomialSyntax.negativeInfinity,
      exprSize,sturmSign_size] <;>
    unfold divisionFactor <;>
    nlinarith [Nat.mul_le_mul_left D hB,Nat.zero_le (D^2*B)]

theorem sturm_local_size {σ : Type} {D B : ℕ} (negative : Bool)
    (previous : RationalExpressionSyntax σ) {p : BoundedPolynomialSyntax σ D}
    (hv : exprSize previous ≤ B) (hp : CoeffBound p B) (hB : 1 ≤ B) :
    8+exprSize (BoundedPolynomialSyntax.leading p)+exprSize previous+
      exprSize (BoundedPolynomialSyntax.endpoint negative p) ≤ 2*remainderFactor D*B := by
  have hl := leading_size hp hB
  have he := endpoint_size negative hp hB
  have hR := remainderFactor_ge D
  have hc : 8+4*(D+1)*B+B+divisionFactor D*B ≤ 2*divisionFactor D*B := by
    unfold divisionFactor
    nlinarith [Nat.zero_le (D^2*B)]
  have hm := Nat.mul_le_mul_right B hR
  nlinarith only [hl,he,hv,hc,hm]

theorem sturmChanges_size {σ : Type} {D : ℕ} (negative : Bool) (n : ℕ) :
    ∀ (previous : RationalExpressionSyntax σ) (p q : BoundedPolynomialSyntax σ D) (B : ℕ),
      exprSize previous ≤ B → CoeffBound p B → CoeffBound q B → 1 ≤ B →
        exprSize (BoundedPolynomialSyntax.sturmChanges negative n previous p q) ≤
          (4*remainderFactor D)^n*B := by
  induction n with
  | zero => intro previous p q B hv hp hq hB; simpa [BoundedPolynomialSyntax.sturmChanges,exprSize] using hB
  | succ n ih =>
    intro previous p q B hv hp hq hB
    have hR : 1 ≤ remainderFactor D := remainderFactor_pos D
    have hC := remainderFactor_ge D
    have hB2 : B+1 ≤ 2*B := by omega
    have hn := coeff_bound_mono (neg_size hp) hB2
    have hr := remainder_size hn (coeff_bound_mono hq (by omega : B ≤ 2*B)) (by omega)
    have hnew : B ≤ 2*remainderFactor D*B := by nlinarith only [hR]
    have he := endpoint_size negative hp hB
    have he' : exprSize (BoundedPolynomialSyntax.endpoint negative p) ≤ 2*remainderFactor D*B := by
      have hh := Nat.mul_le_mul_right B hC
      nlinarith only [he,hh]
    have hrec := ih _ q _ (2*remainderFactor D*B) he' (coeff_bound_mono hq hnew)
      (by convert hr using 1 <;> ring) (hB.trans hnew)
    have hloc := sturm_local_size negative previous hv hp hB
    have hgeo := geometric_step (2*remainderFactor D) B n (by omega)
    simp only [BoundedPolynomialSyntax.sturmChanges,exprSize]
    have heq : 2*(2*remainderFactor D)=4*remainderFactor D := by omega
    rw [heq] at hgeo
    omega

theorem sturmVariation_size {σ : Type} {D B : ℕ} {p q : BoundedPolynomialSyntax σ D}
    (hp : CoeffBound p B) (hq : CoeffBound q B) (hB : 1 ≤ B) :
    exprSize (BoundedPolynomialSyntax.sturmVariation p q) ≤
      4*(4*remainderFactor D)^(D+2)*B := by
  have ht := sturmChanges_size true (D+2) (.constant 0) p q B hB hp hq hB
  have hf := sturmChanges_size false (D+2) (.constant 0) p q B hB hp hq hB
  have hR := remainderFactor_pos D
  have hh := Nat.one_le_pow (D+2) (4*remainderFactor D) (by omega)
  have hm := Nat.mul_le_mul hh hB
  simp only [BoundedPolynomialSyntax.sturmVariation,exprSize]
  nlinarith only [ht,hf,hm]

/-- A root query of storage degrees D,E and coefficient-program size B has
an explicit size bound using only addition, multiplication and powers. -/
theorem rootQuery_size {σ : Type} {D E B : ℕ}
    {H : BoundedPolynomialSyntax σ D} {Q : BoundedPolynomialSyntax σ E}
    (hH : CoeffBound H B) (hQ : CoeffBound Q B) (hB : 1 ≤ B) :
    exprSize (BoundedPolynomialSyntax.rootQuery H Q) ≤ rootFactor (D+E)*B := by
  have hd := derivative_size hH hB
  have hm := mul_size hd hQ (by omega) hB
  have hc : 1+(D+E+1)*(2+(B+2)+B) ≤ 7*(D+E+1)*B := by
    nlinarith [Nat.mul_le_mul_left (D+E+1) hB]
  have hscale : B ≤ 7*(D+E+1)*B := by nlinarith
  have hs := sturmVariation_size (coeff_bound_mono (resize_size hH hB (D+E)) hscale)
    (coeff_bound_mono hm hc) (hB.trans hscale)
  change exprSize (BoundedPolynomialSyntax.sturmVariation _ _) ≤ _
  unfold rootFactor
  nlinarith only [hs]

end DiscreteEntropy.Template.QECost
