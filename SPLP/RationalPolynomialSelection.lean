/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RationalPolynomial

namespace SPLP.RealElimination
noncomputable section
open Polynomial Set
open scoped Classical
variable {ι : Type*} {C : PolynomialSignDomain ι}

theorem PiecewiseRational.select {κ : Type*} [Fintype κ] (a : (ι → ℝ) → κ)
    (ha : ∀ i, C.holds {x | a x = i}) (f : κ → (ι → ℝ) → ℝ)
    (hf : ∀ i, PiecewiseRational C (f i)) : PiecewiseRational C (fun x => f (a x) x) := by
  have h := PiecewiseRational.sum Finset.univ
    (fun i x => if a x = i then f i x else 0)
    (fun i _ => PiecewiseRational.ite {x | a x = i} (ha i) (hf i) (PiecewiseRational.const C 0))
  exact h.congr (fun x => by simp)

namespace RationalPolynomial
variable {p q : (ι → ℝ) → ℝ[X]}

theorem select {κ : Type*} [Fintype κ] (a : (ι → ℝ) → κ)
    (ha : ∀ i, C.holds {x | a x = i}) (f : κ → (ι → ℝ) → ℝ[X])
    (hf : ∀ i, RationalPolynomial C (f i)) : RationalPolynomial C (fun x => f (a x) x) := by
  choose d hd using fun i => (hf i).bounded
  refine ⟨⟨∑ i, d i, fun x => (hd (a x) x).trans ?_⟩,
    fun k => PiecewiseRational.select a ha (fun i x => (f i x).coeff k) (fun i => (hf i).coeff k)⟩
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (d i)) (Finset.mem_univ (a x))

theorem degree_le_set (hp : RationalPolynomial C p) (n : ℕ) :
    C.holds {x | (p x).natDegree ≤ n} := by
  obtain ⟨D, hD⟩ := hp.bounded
  have h := C.iInter (fun k : Fin (D + 1) => {x | n < k.val → (p x).coeff k.val = 0}) (by
    intro k
    by_cases hk : n < k.val
    · simpa only [hk, true_implies] using (hp.coeff k.val).zero_set
    · simpa only [hk, false_implies, setOf_true] using C.univ)
  have he : {x | (p x).natDegree ≤ n} =
      ⋂ k : Fin (D + 1), {x | n < k.val → (p x).coeff k.val = 0} := by
    ext x
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro hx k hk
      exact natDegree_le_iff_coeff_eq_zero.mp hx k.val hk
    · intro hx
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      by_cases hkd : k ≤ D
      · exact hx ⟨k, Nat.lt_succ_of_le hkd⟩ hk
      · exact coeff_eq_zero_of_natDegree_lt ((hD x).trans_lt (lt_of_not_ge hkd))
  exact he.symm ▸ h

theorem degree_eq_set (hp : RationalPolynomial C p) (n : ℕ) :
    C.holds {x | (p x).natDegree = n} := by
  by_cases hn : n = 0
  · subst n
    simpa only [Nat.le_zero] using hp.degree_le_set 0
  have h := C.inter (hp.degree_le_set n) (C.compl (hp.degree_le_set (n - 1)))
  convert h using 1
  ext x
  simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff]
  omega

theorem zero_set (hp : RationalPolynomial C p) : C.holds {x | p x = 0} := by
  obtain ⟨D, hD⟩ := hp.bounded
  have h := C.iInter (fun k : Fin (D + 1) => {x | (p x).coeff k.val = 0})
    (fun k => (hp.coeff k.val).zero_set)
  have he : {x | p x = 0} = ⋂ k : Fin (D + 1), {x | (p x).coeff k.val = 0} := by
    ext x
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro hx k
      simp [hx]
    · intro hx
      apply Polynomial.ext
      intro k
      rw [coeff_zero]
      by_cases hkd : k ≤ D
      · exact hx ⟨k, Nat.lt_succ_of_le hkd⟩
      · exact coeff_eq_zero_of_natDegree_lt ((hD x).trans_lt (lt_of_not_ge hkd))
  exact he.symm ▸ h

theorem nonzero_set (hp : RationalPolynomial C p) : C.holds {x | p x ≠ 0} := C.compl hp.zero_set

theorem leadingCoeff (hp : RationalPolynomial C p) : PiecewiseRational C (fun x => (p x).leadingCoeff) := by
  obtain ⟨D, hD⟩ := hp.bounded
  let a : (ι → ℝ) → Fin (D + 1) := fun x => ⟨(p x).natDegree, Nat.lt_succ_of_le (hD x)⟩
  have ha : ∀ i, C.holds {x | a x = i} := by
    intro i
    simpa only [a, Fin.ext_iff] using hp.degree_eq_set i.val
  simpa only [a, coeff_natDegree] using
    PiecewiseRational.select a ha (fun i x => (p x).coeff i.val) (fun i => hp.coeff i.val)

theorem degree_le_degree_set (hp : RationalPolynomial C p) (hq : RationalPolynomial C q) :
    C.holds {x | (p x).natDegree ≤ (q x).natDegree} := by
  obtain ⟨D, hD⟩ := hq.bounded
  have h := C.iUnion (fun i : Fin (D + 1) =>
    {x | (q x).natDegree = i.val} ∩ {x | (p x).natDegree ≤ i.val})
    (fun i => C.inter (hq.degree_eq_set i.val) (hp.degree_le_set i.val))
  have he : {x | (p x).natDegree ≤ (q x).natDegree} =
      ⋃ i : Fin (D + 1), {x | (q x).natDegree = i.val} ∩ {x | (p x).natDegree ≤ i.val} := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro hx
      exact ⟨⟨(q x).natDegree, Nat.lt_succ_of_le (hD x)⟩, rfl, hx⟩
    · rintro ⟨i, hi, hpi⟩
      rwa [hi]
  exact he.symm ▸ h

theorem X_pow_degree_sub (hp : RationalPolynomial C p) (hq : RationalPolynomial C q) :
    RationalPolynomial C (fun x => (X : ℝ[X]) ^ ((p x).natDegree - (q x).natDegree)) := by
  obtain ⟨D, hD⟩ := hp.bounded
  obtain ⟨E, hE⟩ := hq.bounded
  let a : (ι → ℝ) → Fin (D + 1) × Fin (E + 1) := fun x =>
    (⟨(p x).natDegree, Nat.lt_succ_of_le (hD x)⟩,
      ⟨(q x).natDegree, Nat.lt_succ_of_le (hE x)⟩)
  have ha : ∀ i, C.holds {x | a x = i} := by
    rintro ⟨i, j⟩
    simpa only [a, Prod.mk.injEq, Fin.ext_iff, setOf_and] using
      C.inter (hp.degree_eq_set i.val) (hq.degree_eq_set j.val)
  exact select a ha (fun i _ => (X : ℝ[X]) ^ (i.1.val - i.2.val)) (fun i => const C _)

end RationalPolynomial
end
end SPLP.RealElimination
