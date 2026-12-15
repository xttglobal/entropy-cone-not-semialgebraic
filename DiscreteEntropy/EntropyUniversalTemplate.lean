/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.EntropyTemplateProjection

/-! One computable template covers every existential description with a
fixed polynomial count, degree and auxiliary-variable count. The Boolean
condition on the signs has unrestricted expression length. -/
open scoped BigOperators
namespace DiscreteEntropy.Template
open Entropy

def tupleSuccEquiv (A : Type) (m : ℕ) : (Fin (m+1) → A) ≃ A × (Fin m → A) where
  toFun a := (a 0,fun i => a i.succ)
  invFun a := Fin.cons a.1 a.2
  left_inv a := Fin.cons_self_tail a
  right_inv _ := rfl

/-- Recursive dense polynomial syntax; enumeration requires no choice or
operations on real numbers. The exponent box covers every total-degree-d
polynomial, with the extra coefficients set to zero at specialization. -/
def boxPolynomial {σ : Type} (d : ℕ) : (m : ℕ) → (Fin m → σ) →
    ((Fin m → Fin (d+1)) → σ) → IntegerPolynomialSyntax σ
  | 0, _, c => .var (c Fin.elim0)
  | m+1, x, c => IntegerPolynomialSyntax.sumFin (fun a : Fin (d+1) =>
      .mul (.pow (.var (x 0)) a.val)
        (boxPolynomial d m (fun i => x i.succ) (fun b => c (Fin.cons a b))))

/-- A ternary decision tree selects the acceptance parameter for the exact
sign vector. This avoids dependence on the length of a Boolean expression. -/
def signSelector {σ : Type} : (s : ℕ) → (Fin s → IntegerPolynomialSyntax σ) →
    ((Fin s → SignType) → σ) → PolynomialBooleanSyntax σ
  | 0, _, a => .positive (.var (a Fin.elim0))
  | s+1, p, a =>
    .or (.and (.zero (p 0)) (signSelector s (fun i => p i.succ) (fun t => a (Fin.cons 0 t))))
      (.or (.and (.positive (.neg (p 0)))
        (signSelector s (fun i => p i.succ) (fun t => a (Fin.cons (-1) t))))
        (.and (.positive (p 0))
          (signSelector s (fun i => p i.succ) (fun t => a (Fin.cons 1 t)))))

abbrev FormatParameters (m s d : ℕ) :=
  (Fin s × (Fin m → Fin (d+1))) ⊕ (Fin s → SignType)

def universalSigns (m s d : ℕ) :
    PolynomialBooleanSyntax (Fin m ⊕ FormatParameters m s d) :=
  signSelector s (fun i => boxPolynomial d m Sum.inl (fun a => .inr (.inl (i,a))))
    (fun t => .inr (.inr t))

def universalTemplate (n s d k : ℕ) :
    QuantifiedPolynomialSyntax (Fin n ⊕ FormatParameters (k+n) s d) :=
  existsBlock k (.qf ((universalSigns (k+n) s d).rename
    (Sum.elim (Fin.addCases Sum.inl (fun j => .inr (.inl j))) (fun c => .inr (.inr c)))))

def planeFormatCost (s d k : ℕ) : ℕ := compiledCost (universalTemplate 2 s d k)
def baseFormatCost (s d k : ℕ) : ℕ := compiledCost (imageTemplate (universalTemplate 15 s d k))

noncomputable section
open scoped Classical
open MvPolynomial Set Metric Approximation

theorem boxPolynomial_eval {σ : Type} (d m : ℕ) (x : Fin m → σ)
    (c : (Fin m → Fin (d+1)) → σ) (v : σ → ℝ) :
    (boxPolynomial d m x c).eval v =
      ∑ a : Fin m → Fin (d+1), v (c a)*∏ i, v (x i)^((a i).val) := by
  induction m with
  | zero =>
    simp [boxPolynomial,IntegerPolynomialSyntax.eval]
    congr 2
  | succ m ih =>
    rw [boxPolynomial,eval_sumFin]
    simp only [IntegerPolynomialSyntax.eval,ih]
    rw [← (tupleSuccEquiv (Fin (d+1)) m).symm.sum_comp
      (fun a => v (c a)*∏ i, v (x i)^((a i).val))]
    simp [tupleSuccEquiv,Fintype.sum_prod_type,Fin.prod_univ_succ,
      Finset.mul_sum,mul_left_comm,mul_comm]

theorem signSelector_correct {σ : Type} (s : ℕ)
    (p : Fin s → IntegerPolynomialSyntax σ) (a : (Fin s → SignType) → σ) (v : σ → ℝ) :
    (signSelector s p a).eval v=true ↔
      0 < v (a (fun i => SignType.sign ((p i).eval v))) := by
  induction s with
  | zero =>
    have he : (fun i : Fin 0 => SignType.sign ((p i).eval v))=Fin.elim0 :=
      funext (fun i => Fin.elim0 i)
    simp [signSelector,PolynomialBooleanSyntax.eval,IntegerPolynomialSyntax.eval,he]
  | succ s ih =>
    simp only [signSelector,PolynomialBooleanSyntax.eval,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,IntegerPolynomialSyntax.eval,ih]
    conv_rhs => rw [← Fin.cons_self_tail (fun i => SignType.sign ((p i).eval v))]
    rcases lt_trichotomy ((p 0).eval v) 0 with hn | hz | hp
    · have hs : SignType.sign ((p 0).eval v) = -1 := sign_eq_neg_one_iff.mpr hn
      simp [hs,hn.ne,not_lt_of_ge hn.le,neg_pos.mpr hn]
      rfl
    · simp [hz]
      rfl
    · have hs : SignType.sign ((p 0).eval v)=1 := sign_eq_one_iff.mpr hp
      simp [hs,hp,hp.ne',not_lt_of_ge hp.le]
      rfl

def boxExponent {m d : ℕ} (a : Fin m → Fin (d+1)) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (a i).val)

@[simp] theorem boxExponent_apply {m d : ℕ} (a : Fin m → Fin (d+1)) (i : Fin m) :
    boxExponent a i=(a i).val := rfl

theorem boxExponent_injective (m d : ℕ) :
    Function.Injective (boxExponent : (Fin m → Fin (d+1)) → Fin m →₀ ℕ) := by
  intro a b he
  funext i
  exact Fin.ext (congrArg (fun e => e i) he)

theorem polynomial_box_expansion {m d : ℕ} (P : MvPolynomial (Fin m) ℝ)
    (hP : P.totalDegree ≤ d) :
    P = ∑ a : Fin m → Fin (d+1), monomial (boxExponent a) (P.coeff (boxExponent a)) := by
  ext e
  rw [coeff_sum]
  by_cases he : ∀ i, e i ≤ d
  · let a : Fin m → Fin (d+1) := fun i => ⟨e i,Nat.lt_succ_of_le (he i)⟩
    have ha : boxExponent a=e := by ext i; rfl
    rw [Finset.sum_eq_single a]
    · simp [ha]
    · intro b _ hba
      have hb : boxExponent b ≠ e := by
        intro hb
        exact hba ((boxExponent_injective m d) (hb.trans ha.symm))
      simp [coeff_monomial,hb]
    · simp
  · have hz : P.coeff e=0 := by
      by_contra hz
      apply he
      intro i
      exact (le_degreeOf_of_mem_support i (mem_support_iff.mpr hz)).trans
        ((degreeOf_le_totalDegree P i).trans hP)
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro a _
    have ha : boxExponent a ≠ e := by
      intro ha
      apply he
      intro i
      rw [← ha]
      exact Nat.le_of_lt_succ (a i).isLt
    simp [coeff_monomial,ha]

theorem polynomial_eval_box {m d : ℕ} (P : MvPolynomial (Fin m) ℝ)
    (hP : P.totalDegree ≤ d) (x : Fin m → ℝ) :
    eval x P=∑ a : Fin m → Fin (d+1), P.coeff (boxExponent a)*∏ i, x i^((a i).val) := by
  conv_lhs => rw [polynomial_box_expansion P hP]
  simp only [map_sum,eval_monomial]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

def formatParameters {m s d : ℕ} (P : Fin s → MvPolynomial (Fin m) ℝ)
    (accept : (Fin s → SignType) → Bool) : FormatParameters m s d → ℝ
  | .inl (i,a) => (P i).coeff (boxExponent a)
  | .inr t => if accept t then 1 else 0

theorem universalSigns_correct {m s d : ℕ} (P : Fin s → MvPolynomial (Fin m) ℝ)
    (hP : ∀ i, (P i).totalDegree ≤ d) (accept : (Fin s → SignType) → Bool)
    (x : Fin m → ℝ) :
    (universalSigns m s d).eval (Sum.elim x (formatParameters P accept))=true ↔
      accept (fun i => SignType.sign (eval x (P i)))=true := by
  rw [universalSigns,signSelector_correct]
  have he (i : Fin s) :
      (boxPolynomial d m Sum.inl (fun a => Sum.inr (Sum.inl (i,a)))).eval
        (Sum.elim x (formatParameters P accept))=eval x (P i) := by
    rw [boxPolynomial_eval,polynomial_eval_box (P i) (hP i)]
    rfl
  simp_rw [he]
  simp only [Sum.elim_inr,formatParameters]
  split_ifs with ha <;> simp [ha]

/-- Original-format semantics with arbitrary real coefficients and arbitrary
Boolean dependence on their signs. Repetition of Boolean operations is free. -/
def HasLiftedFormat (n s d k : ℕ) (E : Set (Fin n → ℝ)) : Prop :=
  ∃ P : Fin s → MvPolynomial (Fin (k+n)) ℝ,
    (∀ i, (P i).totalDegree ≤ d) ∧
    ∃ accept : (Fin s → SignType) → Bool,
      E={z | ∃ y : Fin k → ℝ,
        accept (fun i => SignType.sign (eval (Fin.append y z) (P i)))=true}

theorem universalTemplate_correct {n s d k : ℕ}
    (P : Fin s → MvPolynomial (Fin (k+n)) ℝ) (hP : ∀ i, (P i).totalDegree ≤ d)
    (accept : (Fin s → SignType) → Bool) (z : Fin n → ℝ) :
    (universalTemplate n s d k).Holds (Sum.elim z (formatParameters P accept)) ↔
      ∃ y : Fin k → ℝ, accept (fun i => SignType.sign (eval (Fin.append y z) (P i)))=true := by
  rw [universalTemplate,existsBlock_correct]
  apply exists_congr
  intro y
  simp only [QuantifiedPolynomialSyntax.Holds,PolynomialBooleanSyntax.eval_rename]
  have he : (fun i => Sum.elim y (Sum.elim z (formatParameters (d := d) P accept))
      (Sum.elim (Fin.addCases Sum.inl (fun j => Sum.inr (Sum.inl j)))
        (fun c => Sum.inr (Sum.inr c)) i)) =
      Sum.elim (Fin.append y z) (formatParameters (d := d) P accept) := by
    funext i
    rcases i with i | i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    · rfl
  rw [he]
  exact universalSigns_correct P hP accept _

theorem lifted_format_representation {n s d k : ℕ} {E : Set (Fin n → ℝ)}
    (hE : HasLiftedFormat n s d k E) :
    ∃ c : FormatParameters (k+n) s d → ℝ,
      E={z | (universalTemplate n s d k).Holds (Sum.elim z c)} := by
  obtain ⟨P,hP,accept,rfl⟩ := hE
  refine ⟨formatParameters P accept,?_⟩
  ext z
  exact (universalTemplate_correct P hP accept z).symm

theorem plane_lifted_format_gap (s d k : ℕ) (E : Set Plane)
    (hE : IsCompact E) (hne : E.Nonempty) (hf : HasLiftedFormat 2 s d k E) :
    Real.exp (-Real.exp (Real.exp (planeFormatCost s d k))) ≤
      hausdorffDist E GMMCone.fullProjection := by
  obtain ⟨c,rfl⟩ := lifted_format_representation hf
  exact quantified_template_gap (universalTemplate 2 s d k) c hE hne

theorem base_lifted_format_gap (s d k : ℕ) (E : Set (Fin 15 → ℝ))
    (hE : IsCompact E) (hne : E.Nonempty) (hf : HasLiftedFormat 15 s d k E) :
    Real.exp (-Real.exp (Real.exp (baseFormatCost s d k)))/16 ≤
      hausdorffDist E GMMCone.fullNormalized := by
  obtain ⟨c,rfl⟩ := lifted_format_representation hf
  exact full_base_template_gap (universalTemplate 15 s d k) c hE hne

theorem plane_lifted_complexity_lower (s d k : ℕ) (E : Set Plane)
    (hE : IsCompact E) (hne : E.Nonempty) (hf : HasLiftedFormat 2 s d k E)
    (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ Real.exp (-Real.exp 1))
    (hclose : hausdorffDist E GMMCone.fullProjection ≤ ε) :
    Real.log (Real.log (Real.log ε⁻¹)) ≤ (planeFormatCost s d k : ℝ) := by
  obtain ⟨c,rfl⟩ := lifted_format_representation hf
  exact quantified_template_complexity_lower (universalTemplate 2 s d k) c hE hne ε hε hsmall hclose

theorem base_lifted_complexity_lower (s d k : ℕ) (E : Set (Fin 15 → ℝ))
    (hE : IsCompact E) (hne : E.Nonempty) (hf : HasLiftedFormat 15 s d k E)
    (ε : ℝ) (hε : 0 < ε) (hsmall : 16*ε ≤ Real.exp (-Real.exp 1))
    (hclose : hausdorffDist E GMMCone.fullNormalized ≤ ε) :
    Real.log (Real.log (Real.log (16*ε)⁻¹)) ≤ (baseFormatCost s d k : ℝ) := by
  obtain ⟨c,rfl⟩ := lifted_format_representation hf
  exact full_base_template_complexity_lower (universalTemplate 15 s d k) c hE hne ε hε hsmall hclose

end
end DiscreteEntropy.Template
