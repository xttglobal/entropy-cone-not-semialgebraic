/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.QECostSpecialization
import DiscreteEntropy.EntropyUniversalTemplate

/-! Input-format budgets obtained by iterating a scalar arithmetic function.
No quantifier-eliminated formula is constructed to define these budgets. -/
namespace DiscreteEntropy.Template.QECost
open Entropy

def repeatStep : ℕ → ℕ → ℕ
  | 0, B => B
  | n+1, B => eliminationStep (repeatStep n B)

def syntaxBudget : {σ : Type} → QuantifiedPolynomialSyntax σ → ℕ
  | _, .qf p => formulaSize p
  | _, .and p q | _, .or p q => 1+syntaxBudget p+syntaxBudget q
  | _, .not p => 1+syntaxBudget p
  | _, .ex p => eliminationStep (syntaxBudget p)
  | _, .all p => 1+eliminationStep (1+syntaxBudget p)

def universalSize (m s d : ℕ) : ℕ := (3*(8*(d+2))^(m+1)+11)*4^s
def planeBudget (s d k : ℕ) : ℕ := repeatStep k (universalSize (k+2) s d)
def baseBudget (s d k : ℕ) : ℕ := repeatStep 15 (repeatStep k (universalSize (k+15) s d)+132)

theorem repeatStep_mono (n : ℕ) : Monotone (repeatStep n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => exact fun _ _ h => eliminationStep_mono (ih h)

theorem polySize_rename {σ τ : Type} (f : σ → τ) (p : IntegerPolynomialSyntax σ) :
    polySize (p.rename f)=polySize p := by
  induction p <;> simp_all [IntegerPolynomialSyntax.rename,polySize]

theorem formulaSize_rename {σ τ : Type} (f : σ → τ) (p : PolynomialBooleanSyntax σ) :
    formulaSize (p.rename f)=formulaSize p := by
  induction p <;> simp_all [PolynomialBooleanSyntax.rename,formulaSize,polySize_rename]

theorem syntaxBudget_rename {σ τ : Type} (f : σ → τ) (p : QuantifiedPolynomialSyntax σ) :
    syntaxBudget (p.rename f)=syntaxBudget p := by
  induction p generalizing τ with
  | qf p => simp [QuantifiedPolynomialSyntax.rename,syntaxBudget,formulaSize_rename]
  | and p q hp hq | or p q hp hq => simp [QuantifiedPolynomialSyntax.rename,syntaxBudget,hp,hq]
  | not p hp | ex p hp | all p hp => simp [QuantifiedPolynomialSyntax.rename,syntaxBudget,hp]

theorem eliminate_size {σ : Type} (p : QuantifiedPolynomialSyntax σ) :
    formulaSize p.eliminate ≤ syntaxBudget p := by
  induction p with
  | qf p => rfl
  | and p q hp hq | or p q hp hq =>
    simp only [QuantifiedPolynomialSyntax.eliminate,formulaSize,syntaxBudget]
    omega
  | not p hp =>
    simp only [QuantifiedPolynomialSyntax.eliminate,formulaSize,syntaxBudget]
    omega
  | ex p hp => exact eliminateExists_size p.eliminate (syntaxBudget p) hp
  | all p hp =>
    have hh := eliminateExists_size (PolynomialBooleanSyntax.not p.eliminate)
      (1+syntaxBudget p) (by simp only [formulaSize]; omega)
    exact Nat.add_le_add_left hh 1

theorem existsBlock_budget (n : ℕ) {σ : Type} (p : QuantifiedPolynomialSyntax (Fin n ⊕ σ)) :
    syntaxBudget (existsBlock n p)=repeatStep n (syntaxBudget p) := by
  induction n generalizing σ with
  | zero => simp [existsBlock,repeatStep,syntaxBudget_rename]
  | succ n ih => simp [existsBlock,syntaxBudget,repeatStep,ih,syntaxBudget_rename]

theorem poly_sumList_size {σ : Type} (ps : List (IntegerPolynomialSyntax σ)) (B : ℕ)
    (hp : ∀ p ∈ ps, polySize p ≤ B) :
    polySize (IntegerPolynomialSyntax.sumList ps) ≤ 1+ps.length*(B+1) := by
  induction ps with
  | nil => simp [IntegerPolynomialSyntax.sumList,polySize]
  | cons p ps ih =>
    have h0 := hp p (by simp)
    have ht := ih (fun q hq => hp q (by simp [hq]))
    simp only [IntegerPolynomialSyntax.sumList,List.foldr_cons,polySize,List.length_cons] at ht ⊢
    nlinarith only [h0,ht]

theorem poly_sumFin_size {σ : Type} {n : ℕ} (p : Fin n → IntegerPolynomialSyntax σ)
    (B : ℕ) (hp : ∀ i, polySize (p i) ≤ B) :
    polySize (IntegerPolynomialSyntax.sumFin p) ≤ 1+n*(B+1) := by
  have hh := poly_sumList_size (List.ofFn p) B (by
    intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact hp i)
  simpa only [IntegerPolynomialSyntax.sumFin,List.length_ofFn] using hh

theorem boxPolynomial_size {σ : Type} (d m : ℕ) (x : Fin m → σ)
    (c : (Fin m → Fin (d+1)) → σ) :
    polySize (boxPolynomial d m x c) ≤ (8*(d+2))^(m+1) := by
  induction m generalizing σ with
  | zero => simp [boxPolynomial,polySize]; omega
  | succ m ih =>
    have ht (a : Fin (d+1)) : polySize (IntegerPolynomialSyntax.mul
        (.pow (.var (x 0)) a.val)
        (boxPolynomial d m (fun i => x i.succ) (fun b => c (Fin.cons a b)))) ≤
          1+2*(d+1)+(8*(d+2))^(m+1) := by
      have hh := ih (fun i => x i.succ) (fun b => c (Fin.cons a b))
      have ha := a.isLt
      simp only [polySize]
      omega
    have hh := poly_sumFin_size _ _ ht
    have hpow : 8*(d+2) ≤ (8*(d+2))^(m+1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right
        (by omega : 1 ≤ 8*(d+2)) (by omega : 1 ≤ m+1)
    have hm := Nat.mul_le_mul_left (d+1) hpow
    apply hh.trans
    conv_rhs => rw [pow_succ]
    nlinarith only [hpow,hm]

theorem signSelector_size {σ : Type} (s B : ℕ) (p : Fin s → IntegerPolynomialSyntax σ)
    (a : (Fin s → SignType) → σ) (hp : ∀ i, polySize (p i) ≤ B) :
    formulaSize (signSelector s p a) ≤ (3*B+11)*4^s := by
  induction s generalizing σ with
  | zero => simp [signSelector,formulaSize,polySize]
  | succ s ih =>
    have htail (e : SignType) := ih (fun i => p i.succ)
      (fun t => a (Fin.cons e t)) (fun i => hp i.succ)
    have hz := htail 0
    have hn := htail (-1)
    have hpos := htail 1
    have h0 := hp 0
    have hpow : 1 ≤ (4 : ℕ)^s := Nat.one_le_pow _ _ (by decide)
    have hm := Nat.mul_le_mul_left (3*B+11) hpow
    simp only [signSelector,formulaSize,polySize,pow_succ]
    nlinarith only [hz,hn,hpos,h0,hm]

theorem universalSigns_size (m s d : ℕ) :
    formulaSize (universalSigns m s d) ≤ universalSize m s d :=
  signSelector_size s _ _ _ (fun _ => boxPolynomial_size d m _ _)

theorem universalTemplate_budget (n s d k : ℕ) :
    syntaxBudget (universalTemplate n s d k) ≤ repeatStep k (universalSize (k+n) s d) := by
  rw [universalTemplate,existsBlock_budget]
  simp only [syntaxBudget,formulaSize_rename]
  exact repeatStep_mono k (universalSigns_size (k+n) s d)

theorem graphRow_size {m : ℕ} {κ : Type} (j : Fin 2) :
    formulaSize (graphRow (m := m) (κ := κ) j) ≤ 5+4*m := by
  have hh := poly_sumFin_size
    (fun i : Fin m => IntegerPolynomialSyntax.mul
      (.var (Sum.inr (Sum.inr (Sum.inr (j,i))) : Fin m ⊕ (Fin 2 ⊕ ImageParameters m κ)))
      (.var (Sum.inl i))) 3 (fun _ => by simp [polySize])
  simp only [graphRow,formulaSize,polySize]
  omega

theorem imageTemplate_budget {m : ℕ} {κ : Type} (p : QuantifiedPolynomialSyntax (Fin m ⊕ κ)) :
    syntaxBudget (imageTemplate p) ≤ repeatStep m (syntaxBudget p+12+8*m) := by
  rw [imageTemplate,existsBlock_budget]
  apply repeatStep_mono m
  have h0 := graphRow_size (m := m) (κ := κ) 0
  have h1 := graphRow_size (m := m) (κ := κ) 1
  simp only [syntaxBudget,syntaxBudget_rename,formulaSize]
  omega

theorem planeBudget_bounds (s d k : ℕ) :
    formulaSize (universalTemplate 2 s d k).eliminate ≤ planeBudget s d k :=
  (eliminate_size _).trans (universalTemplate_budget 2 s d k)

theorem baseBudget_bounds (s d k : ℕ) :
    formulaSize (imageTemplate (universalTemplate 15 s d k)).eliminate ≤ baseBudget s d k := by
  apply (eliminate_size _).trans
  apply (imageTemplate_budget _).trans
  apply repeatStep_mono 15
  have hh := universalTemplate_budget 15 s d k
  change syntaxBudget (universalTemplate 15 s d k)+12+8*15 ≤ _
  omega

end DiscreteEntropy.Template.QECost
