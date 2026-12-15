/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.QECostSturm

/-! Scalar bounds for the critical polynomial and the finite Tarski-query family. -/
namespace DiscreteEntropy.Template.QECost
open Entropy

def criticalFactor (n D : ℕ) : ℕ :=
  128*(n*D+1)^2*(8*(D+1))*(8*(n*D+1))^n

def exponentFactor (n D : ℕ) : ℕ :=
  (8*(2*D+1))^2*(8*(n*(2*D)+1))^n

theorem mul_storage_size {σ : Type} {D E L B T : ℕ}
    {p : BoundedPolynomialSyntax σ D} {q : BoundedPolynomialSyntax σ E}
    (hL : D+E ≤ L) (hp : CoeffBound p B) (hq : CoeffBound q (T*B))
    (hB : 1 ≤ B) (hT : 1 ≤ T) :
    CoeffBound (BoundedPolynomialSyntax.mul p q) (8*(L+1)*T*B) := by
  have hTB : 1 ≤ T*B := Nat.mul_le_mul hT hB
  apply coeff_bound_mono (mul_size hp hq hB hTB)
  have hBT : B ≤ T*B := by nlinarith only [hT]
  have hc : 2+B+T*B ≤ 4*(T*B) := by omega
  have h1 := Nat.mul_le_mul_right (2+B+T*B) (Nat.add_le_add_right hL 1)
  have h2 := Nat.mul_le_mul_left (L+1) hc
  have h3 : 1 ≤ (L+1)*(T*B) := Nat.mul_le_mul (by omega : 1 ≤ L+1) hTB
  nlinarith only [h1,h2,h3]

theorem productList_degree {σ : Type} (ps : List (PolynomialProgram σ)) (D : ℕ)
    (hp : ∀ p ∈ ps, p.bound ≤ D) :
    (PolynomialProgram.productList ps).bound ≤ ps.length*D := by
  induction ps with
  | nil => simp [PolynomialProgram.productList,PolynomialProgram.constant]
  | cons p ps ih =>
    have h0 := hp p (by simp)
    have ht := ih (fun q hq => hp q (by simp [hq]))
    simp only [PolynomialProgram.productList,PolynomialProgram.mul,List.length_cons]
    nlinarith only [h0,ht]

theorem productList_size {σ : Type} (ps : List (PolynomialProgram σ)) (L B : ℕ)
    (hL : (PolynomialProgram.productList ps).bound ≤ L)
    (hp : ∀ p ∈ ps, CoeffBound p.coefficients B) (hB : 1 ≤ B) :
    CoeffBound (PolynomialProgram.productList ps).coefficients ((8*(L+1))^ps.length*B) := by
  induction ps with
  | nil => simpa [PolynomialProgram.productList,PolynomialProgram.constant] using
      (constant_size (D := 0) (RationalExpressionSyntax.constant 1) hB hB)
  | cons p ps ih =>
    have h0 := hp p (by simp)
    have hs : p.bound+(PolynomialProgram.productList ps).bound ≤ L := hL
    have ht := ih (by omega) (fun q hq => hp q (by simp [hq]))
    have hT : 1 ≤ (8*(L+1))^ps.length := Nat.one_le_pow _ _ (by positivity)
    have hh := mul_storage_size hs h0 ht hB hT
    simp only [PolynomialProgram.productList,PolynomialProgram.mul,List.length_cons,pow_succ]
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh

theorem productFin_degree {σ : Type} {n : ℕ} (p : Fin n → PolynomialProgram σ) (D : ℕ)
    (hp : ∀ i, (p i).bound ≤ D) : (PolynomialProgram.productFin p).bound ≤ n*D := by
  have hh := productList_degree (List.ofFn p) D (by
    intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact hp i)
  simpa only [PolynomialProgram.productFin,List.length_ofFn] using hh

theorem productFin_size {σ : Type} {n : ℕ} (p : Fin n → PolynomialProgram σ) (D B : ℕ)
    (hD : ∀ i, (p i).bound ≤ D) (hp : ∀ i, CoeffBound (p i).coefficients B) (hB : 1 ≤ B) :
    CoeffBound (PolynomialProgram.productFin p).coefficients ((8*(n*D+1))^n*B) := by
  have hh := productList_size (List.ofFn p) (n*D) B (productFin_degree p D hD) (by
    intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact hp i) hB
  simpa only [PolynomialProgram.productFin,List.length_ofFn] using hh

theorem bounded_pow_size {σ : Type} {D : ℕ} (p : BoundedPolynomialSyntax σ D) (n L B : ℕ)
    (hL : D*n ≤ L) (hp : CoeffBound p B) (hB : 1 ≤ B) :
    CoeffBound (BoundedPolynomialSyntax.pow p n) ((8*(L+1))^n*B) := by
  induction n with
  | zero => simpa [BoundedPolynomialSyntax.pow] using
      (constant_size (D := 0) (RationalExpressionSyntax.constant 1) hB hB)
  | succ n ih =>
    have hLn : D*n ≤ L := by nlinarith only [hL]
    have ht := ih hLn
    have hs : D+D*n ≤ L := by nlinarith only [hL]
    have hT : 1 ≤ (8*(L+1))^n := Nat.one_le_pow _ _ (by positivity)
    have hh := mul_storage_size hs hp ht hB hT
    have hpos : 1 ≤ 8*(L+1)*(8*(L+1))^n*B := by
      have := Nat.mul_le_mul hT hB
      nlinarith
    have hr := resize_size hh hpos (D*(n+1))
    simp only [BoundedPolynomialSyntax.pow,pow_succ]
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hr

theorem replaceZero_size {σ : Type} (p : PolynomialProgram σ) (D B : ℕ)
    (hD : p.bound ≤ D) (hp : CoeffBound p.coefficients B) (hB : 1 ≤ B) :
    CoeffBound (PolynomialProgram.replaceZero p).coefficients (8*(D+1)*B) := by
  intro i
  have hl := leading_size hp hB
  have hc := constant_size (σ := σ) (D := p.bound) (RationalExpressionSyntax.constant 1) hB hB i
  have hi := hp i
  simp only [PolynomialProgram.replaceZero,BoundedPolynomialSyntax.chooseZero,exprSize]
  have hm := Nat.mul_le_mul_right (4*B) hD
  nlinarith only [hl,hc,hi,hm,hB]

theorem familyProduct_degree {σ : Type} {n : ℕ} (p : Fin n → PolynomialProgram σ)
    (D : ℕ) (hD : ∀ i, (p i).bound ≤ D) :
    (PolynomialProgram.familyProduct p).bound ≤ n*D :=
  productFin_degree (fun i => PolynomialProgram.replaceZero (p i)) D hD

theorem familyProduct_size {σ : Type} {n : ℕ} (p : Fin n → PolynomialProgram σ)
    (D B : ℕ) (hD : ∀ i, (p i).bound ≤ D)
    (hp : ∀ i, CoeffBound (p i).coefficients B) (hB : 1 ≤ B) :
    CoeffBound (PolynomialProgram.familyProduct p).coefficients
      ((8*(n*D+1))^n*(8*(D+1)*B)) := by
  exact productFin_size (fun i => PolynomialProgram.replaceZero (p i)) D (8*(D+1)*B)
    hD (fun i => replaceZero_size (p i) D B (hD i) (hp i) hB) (by nlinarith)

theorem critical_degree {σ : Type} (p : PolynomialProgram σ) (D : ℕ) (hD : p.bound ≤ D) :
    (PolynomialProgram.critical p).bound ≤ 2*D := by
  change p.bound+p.bound ≤ 2*D
  omega

theorem critical_size {σ : Type} (p : PolynomialProgram σ) (D B : ℕ)
    (hD : p.bound ≤ D) (hp : CoeffBound p.coefficients B) (hB : 1 ≤ B) :
    CoeffBound (PolynomialProgram.critical p).coefficients (128*(D+1)^2*B) := by
  have hd := coeff_bound_mono (derivative_size hp hB) (by omega : B+2 ≤ 3*B)
  have hr := replaceZero_size (PolynomialProgram.derivative p) D (3*B) hD hd (by omega)
  have hm := mul_size hp hr hB (by nlinarith : 1 ≤ 8*(D+1)*(3*B))
  apply coeff_bound_mono hm
  change 1+(p.bound+p.bound+1)*(2+B+8*(D+1)*(3*B)) ≤ _
  have hh := Nat.mul_le_mul_right (2+B+8*(D+1)*(3*B)) (by omega : p.bound+p.bound+1 ≤ 2*D+1)
  nlinarith [Nat.zero_le (D^2*B)]

theorem critical_family_size {σ : Type} {n : ℕ} (p : Fin n → PolynomialProgram σ)
    (D B : ℕ) (hD : ∀ i, (p i).bound ≤ D)
    (hp : ∀ i, CoeffBound (p i).coefficients B) (hB : 1 ≤ B) :
    CoeffBound (PolynomialProgram.critical (PolynomialProgram.familyProduct p)).coefficients
      (criticalFactor n D*B) := by
  have hf := familyProduct_size p D B hD hp hB
  have hpow : 1 ≤ (8*(n*D+1))^n := Nat.one_le_pow _ _ (by positivity)
  have hpos : 1 ≤ (8*(n*D+1))^n*(8*(D+1)*B) :=
    Nat.mul_le_mul hpow (Nat.mul_le_mul (by omega : 1 ≤ 8*(D+1)) hB)
  have hh := critical_size _ (n*D) _ (familyProduct_degree p D hD) hf hpos
  unfold criticalFactor
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh

theorem exponentProduct_degree {σ : Type} {n : ℕ} (p : Fin n → PolynomialProgram σ)
    (D : ℕ) (hD : ∀ i, (p i).bound ≤ D) (e : Fin n → Fin 3) :
    (PolynomialProgram.exponentProduct p e).bound ≤ n*(2*D) := by
  apply productFin_degree _ (2*D)
  intro i
  have he : (e i).val ≤ 2 := by omega
  have hi := hD i
  change (p i).bound*(e i).val ≤ 2*D
  nlinarith [Nat.mul_le_mul hi he]

theorem exponentProduct_size {σ : Type} {n : ℕ} (p : Fin n → PolynomialProgram σ)
    (D B : ℕ) (hD : ∀ i, (p i).bound ≤ D)
    (hp : ∀ i, CoeffBound (p i).coefficients B) (hB : 1 ≤ B) (e : Fin n → Fin 3) :
    CoeffBound (PolynomialProgram.exponentProduct p e).coefficients (exponentFactor n D*B) := by
  have hd (i) : (PolynomialProgram.pow (p i) (e i).val).bound ≤ 2*D := by
    have he : (e i).val ≤ 2 := by omega
    change (p i).bound*(e i).val ≤ 2*D
    nlinarith [Nat.mul_le_mul (hD i) he]
  have hc (i) : CoeffBound (PolynomialProgram.pow (p i) (e i).val).coefficients
      ((8*(2*D+1))^2*B) := by
    have hh := bounded_pow_size (p i).coefficients (e i).val (2*D) B (hd i) (hp i) hB
    apply coeff_bound_mono hh
    apply Nat.mul_le_mul_right B
    exact Nat.pow_le_pow_right (by omega : 1 ≤ 8*(2*D+1)) (by omega : (e i).val ≤ 2)
  have hpow : 1 ≤ (8*(2*D+1))^2 := Nat.one_le_pow _ _ (by positivity)
  have hh := productFin_size (fun i => PolynomialProgram.pow (p i) (e i).val)
    (2*D) ((8*(2*D+1))^2*B) hd hc (Nat.mul_le_mul hpow hB)
  simpa only [PolynomialProgram.exponentProduct,exponentFactor,
    Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh

end DiscreteEntropy.Template.QECost
